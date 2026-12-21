//
// Created by Dottik on 30/11/2025.
//

#include "ControlFlowAnalyzer.hpp"

#include "DenominatorAnalysis.hpp"
#include "Deserializer.hpp"
#include "SSABuilder.hpp"
#include "FloatingPointClassify.hpp"
#include "SafetyGuard.hpp"

#include <array>
#include <bitset>
#include <boost/container/flat_map.hpp>
#include <boost/container/small_vector.hpp>
#include <cmath>
#include <deque>
#include <boost/unordered/unordered_flat_set.hpp>
#include <functional>
#include <numeric>
#include <libassert/assert.hpp>
#include <ranges>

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

void ControlFlowAnalyzer::LinkBasicBlocks(std::vector<BasicBlock> &blocks) {
    // lookup map (Leader Instruction -> Block ID)
    // speeds up finding the block id for leaders, else this shit will be so slow we'll cry on big scripts.
    std::map<LiftedInstruction *, int32_t> leaderToBlockId;
    for (const auto &block : blocks) {
        leaderToBlockId[block.lpHead] = block.dwBlockId;
    }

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
            if ((currentBlock.lpTail->operation == LiftedOperation::FORNLOOP || currentBlock.lpTail->operation == LiftedOperation::FORGLOOP) &&
                currentBlock.bType == BlockType::LoopLatch) {
                int32_t offset = GetJumpOffset(currentBlock.lpTail);
                LiftedInstruction *target = (currentBlock.lpTail) + offset;
                // the back-edge resumes one word past its operand, so NOPs between the prep and there run only on entry
                for (auto *cursor = target; cursor > blocks.front().lpHead && cursor->operation == LiftedOperation::NOP;) {
                    --cursor;
                    const auto operation = cursor->operation;
                    if ((operation == LiftedOperation::FORNPREP || operation == LiftedOperation::FORGPREP || operation == LiftedOperation::FORGPREP_INEXT ||
                         operation == LiftedOperation::FORGPREP_NEXT) &&
                        !cursor->operands.empty() && !currentBlock.lpTail->operands.empty() &&
                        cursor->operands[0].value.reg == currentBlock.lpTail->operands[0].value.reg && leaderToBlockId.contains(cursor)) {
                        target = cursor;
                        break;
                    }
                }
                LiftedInstruction *header = target;

                // In the canonical layout the back-edge lands on the FORxPREP word. A shuffled layout
                // puts the body-start block there instead, so trust the FORxPREP that jumps to this
                // latch. Pairing the wrong block invents a natural loop over unrelated code and
                // swallows the rest of the function.
                uint32_t naiveTargetId = static_cast<uint32_t>(-1);
                if (const auto naiveIt = leaderToBlockId.find(target); naiveIt != leaderToBlockId.end())
                    naiveTargetId = static_cast<uint32_t>(naiveIt->second);
                const bool targetIsForPrep = [&] {
                    const auto it = leaderToBlockId.find(target);
                    if (it == leaderToBlockId.end())
                        return false;
                    const auto &tail = blocks.at(it->second).lpTail;
                    return tail &&
                           (tail->operation == LiftedOperation::FORNPREP || tail->operation == LiftedOperation::FORGPREP ||
                            tail->operation == LiftedOperation::FORGPREP_INEXT || tail->operation == LiftedOperation::FORGPREP_NEXT) &&
                           !tail->operands.empty() && !currentBlock.lpTail->operands.empty() &&
                           tail->operands[0].value.reg == currentBlock.lpTail->operands[0].value.reg;
                }();
                if (!targetIsForPrep && !currentBlock.lpTail->operands.empty()) {
                    const int32_t baseRegister = currentBlock.lpTail->operands[0].value.reg;
                    for (const auto &candidate : blocks) {
                        const auto *tail = candidate.lpTail;
                        if (!tail || (tail->operation != LiftedOperation::FORNPREP && tail->operation != LiftedOperation::FORGPREP &&
                                      tail->operation != LiftedOperation::FORGPREP_INEXT && tail->operation != LiftedOperation::FORGPREP_NEXT))
                            continue;
                        if (tail->operands.empty() || tail->operands[0].value.reg != baseRegister)
                            continue;
                        const auto throughGlue = [&](const LiftedInstruction *at) {
                            for (int hop = 0; hop < 8 && at && at->operation == LiftedOperation::JUMP; ++hop)
                                at += GetJumpOffset(at);
                            return at;
                        };
                        if (tail + GetJumpOffset(tail) != currentBlock.lpHead &&
                            (currentBlock.dwBlockId + 1 >= blocks.size() ||
                             throughGlue(tail + GetJumpOffset(tail)) != throughGlue(currentBlock.lpTail + 1)))
                            continue;
                        // The naive target is already the prep's fallthrough body start when the layout is
                        // canonical (level-1 inserts move the body but keep it on that chain). Re-pointing
                        // there loses the loop, so only step in when the back-edge lands elsewhere.
                        if (candidate.ifStatementFalse.has_value()) {
                            uint32_t bodyStart = *candidate.ifStatementFalse;
                            bool sameBody = false;
                            for (int hop = 0; hop < 4 && bodyStart < blocks.size(); ++hop) {
                                if (bodyStart == naiveTargetId) {
                                    sameBody = true;
                                    break;
                                }
                                const auto &glue = blocks[bodyStart];
                                if (glue.successors.size() != 1 || !glue.lpHead ||
                                    std::ranges::any_of(glue.lpHead, glue.lpTail + 1, [](const LiftedInstruction &instruction) {
                                        return instruction.operation != LiftedOperation::NOP && instruction.operation != LiftedOperation::JUMP;
                                    }))
                                    break;
                                bodyStart = glue.successors.front();
                            }
                            if (sameBody)
                                continue;
                        }
                        header = candidate.lpTail;
                        ExplainDetail(
                            currentBlock, "link: {} back-edge lands on a shuffled body-start block; B{} prep jumps here",
                            OperationToString(currentBlock.lpTail->operation), candidate.dwBlockId
                        );
                        break;
                    }
                }

                nextInstructions.push_back(header);

                currentBlock.loopHeader = GetBlockIdAtInstruction(header, leaderToBlockId);
                blocks.at(*currentBlock.loopHeader).loopLatch = i; // current block is exit for the loop.
                ExplainDetail(
                    currentBlock, "link: {} back-edge selects B{} as loop header", OperationToString(currentBlock.lpTail->operation), *currentBlock.loopHeader
                );
                ExplainDetail(
                    blocks.at(*currentBlock.loopHeader), "link: B{} {} selects this block as loop header", i, OperationToString(currentBlock.lpTail->operation)
                );

                nextInstructions.push_back(currentBlock.lpTail + 1);
                currentBlock.loopLatch = i /* self */;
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
                if (const auto *landing = currentBlock.lpTail + offset; currentBlock.lpTail->operation == LiftedOperation::FORNPREP &&
                                                                        landing->operation == LiftedOperation::FORNLOOP &&
                                                                        landing->operands[0].value.reg == currentBlock.lpTail->operands[0].value.reg &&
                                                                        landing + GetJumpOffset(landing) != currentBlock.lpTail &&
                                                                        (landing + GetJumpOffset(landing))->operation == LiftedOperation::FORNPREP)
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
                case LiftedOperation::FORGLOOP: // uses aux.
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
            // a shuffled layout can put the body after its latch, so the back-edge jumps forward
            if (const int32_t offset = GetJumpOffset(tailInst); offset != 0) {
                block.bType = BlockType::LoopLatch;
                ExplainDetail(block, "partition: {} offset {} creates loop latch", OperationToString(tailInst->operation), GetJumpOffset(tailInst));
            }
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

AnalyzedFunction ControlFlowAnalyzer::DetermineBasicBlocksInternal(LiftedFunction *lpLiftedFunction) {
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

void ControlFlowAnalyzer::IdentifyStructuresInternal(AnalyzedFunction &func) {
    auto &blocks = func.basicBlocks;
    if (blocks.empty())
        return;

    const auto domInfo = AnalyzeDenominators(func);
    std::vector<std::pair<size_t, size_t>> domRanges(blocks.size());
    std::vector<std::pair<int32_t, bool>> domWalk;
    size_t domOrder = 0;
    for (const auto &[id, info] : domInfo)
        if (info.idom == -1)
            domWalk.emplace_back(id, false);
    while (!domWalk.empty()) {
        Fission::CheckDecompileDeadline();
        const auto [id, closing] = domWalk.back();
        domWalk.pop_back();
        if (id < 0 || static_cast<size_t>(id) >= domRanges.size())
            continue;
        auto &range = domRanges[id];
        if (closing) {
            range.second = domOrder;
            continue;
        }
        if (range.first != 0)
            continue;
        range.first = ++domOrder;
        domWalk.emplace_back(id, true);
        if (const auto info = domInfo.find(id); info != domInfo.end())
            for (auto child = info->second.children.rbegin(); child != info->second.children.rend(); ++child)
                domWalk.emplace_back(*child, false);
    }

    auto dominates = [&](int32_t header, int32_t latchCandidate) -> bool {
        if (header >= 0 && latchCandidate >= 0 && static_cast<size_t>(header) < domRanges.size() && static_cast<size_t>(latchCandidate) < domRanges.size() &&
            domRanges[header].first != 0 && domRanges[latchCandidate].first != 0) {
            Fission::CheckDecompileDeadline();
            return domRanges[header].first <= domRanges[latchCandidate].first && domRanges[latchCandidate].first <= domRanges[header].second;
        }
        int32_t cur = latchCandidate;
        while (cur != -1) {
            Fission::CheckDecompileDeadline();
            if (cur == header)
                return true;
            auto it = domInfo.find(cur);
            if (it == domInfo.end())
                return false;
            cur = it->second.idom;
        }
        return false;
    };

    // visited marks for the per-loop searches below: a new epoch clears them without touching every block
    struct VisitMarks {
        std::vector<uint32_t> stamp;
        uint32_t epoch = 0;
        void Begin(size_t size) {
            if (stamp.size() < size)
                stamp.resize(size, 0);
            if (++epoch == 0) {
                std::ranges::fill(stamp, 0);
                epoch = 1;
            }
        }
        bool Seen(uint32_t id) const { return stamp[id] == epoch; }
        void Mark(uint32_t id) { stamp[id] = epoch; }
    };
    VisitMarks reachMarks, regionMarks, chainMarks, sharedHeaderMarks, risingMarks, repeatArmMarks;

    auto reachesBefore = [&](uint32_t start, uint32_t target, uint32_t stop) {
        if (start == target)
            return true;
        // The forward search never expands the start when it is the stop; mirror that here so
        // the reversed search below cannot "find" the barrier itself.
        if (start == stop)
            return false;
        if (start >= blocks.size() || target >= blocks.size())
            return false;
        // When the stop dominates the target (a loop header above its latch), search backward
        // from the target: the barrier cuts the region small (the loop body), while forward
        // search from the start would scan everything downstream. Reversal preserves the answer
        // (a stop-avoiding path exists one way iff it exists the other).
        reachMarks.Begin(blocks.size());
        if (stop < blocks.size() && dominates(stop, target)) {
            std::vector<uint32_t> pending{target};
            while (!pending.empty()) {
                Fission::CheckDecompileDeadline();
                const uint32_t current = pending.back();
                pending.pop_back();
                if (current == start)
                    return true;
                if (current >= blocks.size() || reachMarks.Seen(current) || current == stop)
                    continue;
                reachMarks.Mark(current);
                for (const uint32_t prev : blocks[current].predecessors)
                    if (prev < blocks.size() && !reachMarks.Seen(prev))
                        pending.push_back(prev);
            }
            return false;
        }
        std::queue<uint32_t> pending;
        pending.push(start);
        reachMarks.Mark(start);
        while (!pending.empty()) {
            Fission::CheckDecompileDeadline();
            const uint32_t current = pending.front();
            pending.pop();
            if (current == target)
                return true;
            if (current == stop)
                continue;
            for (const uint32_t next : blocks[current].successors)
                if (next < blocks.size() && !reachMarks.Seen(next)) {
                    reachMarks.Mark(next);
                    pending.push(next);
                }
        }
        return false;
    };

    const LiftedInstruction *const firstInstruction = func.lpLiftedFunction->instructions.data();
    std::vector<int32_t> blockAtLeader(func.lpLiftedFunction->instructions.size() + 1, -1);
    for (const BasicBlock &b : blocks)
        if (b.lpHead && b.bType != BlockType::Dead)
            blockAtLeader[b.lpHead - firstInstruction] = static_cast<int32_t>(b.dwBlockId);

    // Luau leaves a while/repeat loop only through the instruction after its JUMPBACK; both the failing test and
    // every `break` target it. A multi-block condition (`while a or b`) exits from a block other than the header.
    auto exitAfterLatchImpl = [&](const BasicBlock &latch, const BasicBlock &header) -> std::optional<uint32_t> {
        if (!latch.lpTail || !header.lpHead || latch.lpTail < header.lpHead)
            return std::nullopt;
        const auto &instructions = func.lpLiftedFunction->instructions;
        auto afterIndex = static_cast<size_t>(latch.lpTail - firstInstruction) + 1;
        // Luau threads a jump to the loop end through the forward JUMPs that follow it (the skip over an enclosing else)
        const auto exitAt = [&](size_t index) -> std::optional<uint32_t> {
            if (index >= blockAtLeader.size() || blockAtLeader[index] < 0)
                return std::nullopt;
            const auto &after = blocks[blockAtLeader[index]];
            // a relaid body can sit past the latch; what still runs back into the latch is inside the loop
            if (reachesBefore(after.dwBlockId, latch.dwBlockId, header.dwBlockId))
                return std::nullopt;
            for (const uint32_t pred : after.predecessors)
                if (pred < blocks.size() && blocks[pred].lpHead && blocks[pred].lpHead >= header.lpHead && blocks[pred].lpTail <= latch.lpTail)
                    return after.dwBlockId;
            return std::nullopt;
        };
        // a bare jump the loop falls into is the exit only if no break was threaded past it to its target
        std::optional<uint32_t> layoutExit, bareJumpExit;
        for (int hops = 0; hops < 8 && afterIndex < instructions.size(); ++hops) {
            // a zero-length jump is lifted as NOP; the exit starts after it
            size_t next = afterIndex;
            while (next < instructions.size() && instructions[next].operation == LiftedOperation::NOP)
                ++next;
            auto exit = exitAt(afterIndex);
            if (!exit && next != afterIndex)
                exit = exitAt(next);
            const bool jumps = next < instructions.size() && instructions[next].operation == LiftedOperation::JUMP && GetJumpOffset(&instructions[next]) > 0;
            if (exit) {
                if (!jumps || blocks[*exit].lpHead != &instructions[next] || blocks[*exit].lpTail != &instructions[next]) {
                    layoutExit = exit;
                    break;
                }
                bareJumpExit = bareJumpExit.value_or(*exit);
            }
            if (!jumps)
                break;
            afterIndex = next + static_cast<size_t>(GetJumpOffset(&instructions[next]));
        }
        if (!layoutExit)
            layoutExit = bareJumpExit;
        // A scrambled layout can put an inverted header test ahead of its exit, so the physical block after an
        // unconditional latch is unrelated to the loop's continuation. A header test's arm that cannot reach the
        // latch without re-entering the header is the real exit, unless it is an early return that never reaches
        // the continuation layout placed after the latch.
        const bool forPrepHeader =
            header.lpTail && (header.lpTail->operation == LiftedOperation::FORNPREP || header.lpTail->operation == LiftedOperation::FORGPREP ||
                              header.lpTail->operation == LiftedOperation::FORGPREP_INEXT || header.lpTail->operation == LiftedOperation::FORGPREP_NEXT);
        if (!forPrepHeader && header.bType == BlockType::LoopHeader && header.bTerminator == BlockTerminator::Conditional && header.successors.size() == 2) {
            std::optional<uint32_t> candidate;
            for (const uint32_t successor : header.successors) {
                if (successor == latch.dwBlockId || successor == header.dwBlockId || reachesBefore(successor, latch.dwBlockId, header.dwBlockId))
                    continue;
                if (candidate && *candidate != successor)
                    candidate.reset();
                else if (!candidate)
                    candidate = successor;
            }
            if (candidate && layoutExit && reachesBefore(*candidate, *layoutExit, header.dwBlockId))
                return candidate;
        }
        return layoutExit;
    };

    // Post-dominator tree (Cooper-Harvey-Kennedy on the reversed graph), built on first use: structure identification
    // never rewires an edge. A block ending the function, or jumping out of range, feeds the virtual exit; a block that
    // reaches no exit is post-dominated by every block.
    const uint32_t blockCount = static_cast<uint32_t>(blocks.size()), postExit = blockCount;
    std::vector<uint32_t> postRank, postIdom, postEnter, postLeave, reachStamp, reachCounts, reachTouched, risingStack;
    uint32_t reachEpoch = 0;
    const auto postDominatorTree = [&] {
        if (!postIdom.empty())
            return;
        std::vector<std::vector<uint32_t>> reversed(blockCount + 1);
        {
            for (uint32_t id = 0; id < blockCount; ++id) {
                bool terminal = blocks[id].successors.empty();
                for (const uint32_t successor : blocks[id].successors) {
                    if (successor >= blockCount) {
                        terminal = true;
                        continue;
                    }
                    reversed[successor].push_back(id);
                }
                if (terminal)
                    reversed[postExit].push_back(id);
            }
        }
        std::vector<uint32_t> postorder;
        postRank.assign(blockCount + 1, UINT32_MAX);
        {
            std::vector<std::pair<uint32_t, size_t>> stack{{postExit, 0}};
            postRank[postExit] = 0;
            while (!stack.empty()) {
                auto &[id, next] = stack.back();
                if (next < reversed[id].size()) {
                    const uint32_t predecessor = reversed[id][next++];
                    if (postRank[predecessor] == UINT32_MAX) {
                        postRank[predecessor] = 0;
                        stack.emplace_back(predecessor, 0);
                    }
                    continue;
                }
                postRank[id] = static_cast<uint32_t>(postorder.size());
                postorder.push_back(id);
                stack.pop_back();
            }
        }
        postIdom.assign(blockCount + 1, UINT32_MAX);
        postIdom[postExit] = postExit;
        const auto intersect = [&](uint32_t a, uint32_t b) {
            while (a != b) {
                while (postRank[a] < postRank[b])
                    a = postIdom[a];
                while (postRank[b] < postRank[a])
                    b = postIdom[b];
            }
            return a;
        };
        for (bool changed = true; changed;) {
            changed = false;
            for (auto it = postorder.rbegin(); it != postorder.rend(); ++it) {
                const uint32_t id = *it;
                if (id == postExit)
                    continue;
                uint32_t next = UINT32_MAX;
                const auto consider = [&](uint32_t successor) {
                    if (postIdom[successor] != UINT32_MAX)
                        next = next == UINT32_MAX ? successor : intersect(successor, next);
                };
                bool terminal = blocks[id].successors.empty();
                for (const uint32_t successor : blocks[id].successors)
                    if (successor >= blockCount)
                        terminal = true;
                    else if (postRank[successor] != UINT32_MAX)
                        consider(successor);
                if (terminal)
                    consider(postExit);
                if (next != UINT32_MAX && postIdom[id] != next) {
                    postIdom[id] = next;
                    changed = true;
                }
            }
        }
        // entry/exit times on the tree: a block post-dominates another when its interval holds the other's
        std::vector<std::vector<uint32_t>> children(blockCount + 1);
        for (uint32_t id = 0; id < blockCount; ++id)
            if (postIdom[id] != UINT32_MAX)
                children[postIdom[id]].push_back(id);
        postEnter.assign(blockCount + 1, 0);
        postLeave.assign(blockCount + 1, 0);
        reachStamp.assign(blockCount, 0);
        uint32_t clock = 0;
        std::vector<std::pair<uint32_t, size_t>> walk{{postExit, 0}};
        postEnter[postExit] = clock++;
        while (!walk.empty()) {
            auto &[id, next] = walk.back();
            if (next < children[id].size()) {
                const uint32_t child = children[id][next++];
                postEnter[child] = clock++;
                walk.emplace_back(child, 0);
                continue;
            }
            postLeave[id] = clock++;
            walk.pop_back();
        }
    };

    // An O2-inlined `return` leaves the loop through code placed inside it, past the natural exit. Every
    // non-returning exit then runs straight into the return label, which is the loop's real exit.
    auto joinedExitImpl = [&](const BasicBlock &latch, const BasicBlock &header) -> std::optional<uint32_t> {
        const auto natural = exitAfterLatchImpl(latch, header);
        if (!natural)
            return std::nullopt;
        regionMarks.Begin(blocks.size());
        std::vector<uint32_t> pending{latch.dwBlockId};
        regionMarks.Mark(header.dwBlockId);
        regionMarks.Mark(latch.dwBlockId);
        while (!pending.empty()) {
            const uint32_t current = pending.back();
            pending.pop_back();
            for (const uint32_t pred : blocks[current].predecessors)
                if (pred < blocks.size() && !regionMarks.Seen(pred) && pred > header.dwBlockId && pred < latch.dwBlockId) {
                    regionMarks.Mark(pred);
                    pending.push_back(pred);
                }
        }
        const auto region = [&](uint32_t id) { return regionMarks.Seen(id); };
        // Collect escaping successors first: chaining each one floods forward through the whole
        // downstream graph, O(remaining blocks) per loop. Simple loops have a single exit, decided
        // without computing any chain.
        std::vector<uint32_t> exitSuccs;
        for (uint32_t id = header.dwBlockId; id <= latch.dwBlockId; ++id) {
            if (!region(id))
                continue;
            for (const uint32_t succ : blocks[id].successors) {
                if (succ >= blocks.size() || region(succ) || std::ranges::find(exitSuccs, succ) != exitSuccs.end())
                    continue;
                if (!blocks[succ].successors.empty())
                    exitSuccs.push_back(succ);
            }
        }
        if (exitSuccs.size() < 2)
            return std::nullopt;
        // a rising forward flood is the same relation reversed, so a falling flood from `natural` marks exactly what reaches it
        {
            uint32_t lowest = *natural;
            for (const uint32_t start : exitSuccs)
                if (start < latch.dwBlockId && start <= *natural)
                    lowest = (std::min)(lowest, start);
            risingMarks.Begin(blocks.size());
            risingMarks.Mark(*natural);
            std::vector<uint32_t> pending{*natural};
            while (!pending.empty()) {
                const uint32_t current = pending.back();
                pending.pop_back();
                for (const uint32_t pred : blocks[current].predecessors)
                    if (pred < current && pred >= lowest && !risingMarks.Seen(pred)) {
                        risingMarks.Mark(pred);
                        pending.push_back(pred);
                    }
            }
            if (std::ranges::none_of(exitSuccs, [&](uint32_t start) { return start < latch.dwBlockId && (start > *natural || !risingMarks.Seen(start)); }))
                return std::nullopt;
        }
        // the first block, in the forward flood from the first exit, that every exit reaches and that post-dominates them
        postDominatorTree();
        const auto postDominates = [&](uint32_t start, uint32_t candidate) {
            if (start >= blockCount || postRank[start] == UINT32_MAX)
                return true;
            return candidate < blockCount && postRank[candidate] != UINT32_MAX && postEnter[candidate] <= postEnter[start] &&
                   postLeave[start] <= postLeave[candidate];
        };
        // every candidate sits on the tree path above the exits' nearest common post-dominator; none past the latch, none at all
        {
            std::optional<uint32_t> common;
            for (const uint32_t start : exitSuccs) {
                if (start >= blockCount || postRank[start] == UINT32_MAX)
                    continue;
                uint32_t joined = common ? *common : start;
                while (joined != postExit && !postDominates(start, joined))
                    joined = postIdom[joined];
                common = joined;
            }
            if (common) {
                uint32_t above = *common;
                while (above != postExit && above <= latch.dwBlockId)
                    above = postIdom[above];
                if (above == postExit)
                    return std::nullopt;
            }
        }
        // one rising flood from each later exit counts what it reaches, so a candidate all of them reach is covered by all
        bool counted = false;
        const auto countReach = [&] {
            if (reachCounts.empty())
                reachCounts.assign(blockCount, 0);
            for (const uint32_t touched : reachTouched)
                reachCounts[touched] = 0;
            reachTouched.clear();
            for (auto start = exitSuccs.begin() + 1; start != exitSuccs.end(); ++start) {
                if (++reachEpoch == 0) {
                    std::ranges::fill(reachStamp, 0);
                    reachEpoch = 1;
                }
                reachStamp[*start] = reachEpoch;
                ++reachCounts[*start];
                reachTouched.push_back(*start);
                risingStack.assign(1, *start);
                while (!risingStack.empty()) {
                    const uint32_t id = risingStack.back();
                    risingStack.pop_back();
                    for (const uint32_t successor : blocks[id].successors)
                        if (successor > id && successor < blockCount && reachStamp[successor] != reachEpoch) {
                            reachStamp[successor] = reachEpoch;
                            ++reachCounts[successor];
                            reachTouched.push_back(successor);
                            risingStack.push_back(successor);
                        }
                }
            }
            counted = true;
        };
        chainMarks.Begin(blocks.size());
        std::vector<uint32_t> flood{exitSuccs.front()};
        while (!flood.empty()) {
            const uint32_t candidate = flood.back();
            flood.pop_back();
            if (candidate >= blocks.size() || chainMarks.Seen(candidate))
                continue;
            chainMarks.Mark(candidate);
            for (const uint32_t successor : blocks[candidate].successors)
                if (successor > candidate)
                    flood.push_back(successor);
            if (candidate <= latch.dwBlockId || !std::ranges::all_of(exitSuccs, [&](uint32_t start) { return postDominates(start, candidate); }))
                continue;
            if (!counted)
                countReach();
            if (reachCounts[candidate] == exitSuccs.size() - 1)
                return candidate == *natural ? std::nullopt : std::optional{candidate};
        }
        return std::nullopt;
    };

    auto exitAfterLatch = [&](const BasicBlock &latch, const BasicBlock &header) -> std::optional<uint32_t> { return exitAfterLatchImpl(latch, header); };
    boost::unordered_flat_map<std::pair<uint32_t, uint32_t>, std::optional<uint32_t>> joinedExits;
    auto joinedExit = [&](uint32_t exit, const BasicBlock &latch, const BasicBlock &header) -> uint32_t {
        const auto key = std::make_pair(latch.dwBlockId, header.dwBlockId);
        auto known = joinedExits.find(key);
        if (known == joinedExits.end()) {
            known = joinedExits.emplace(key, joinedExitImpl(latch, header)).first;
        }
        return known->second.value_or(exit);
    };

    // True when `start` re-enters `header` through another back-edge without first passing an enclosing loop's
    // header (which precedes it): the loops share this header, so `start` is inside the outer one, not an exit.
    // Searched backward from the header over predecessors: the latch and sub-header barriers cut the
    // region to the sharing loops, while forward search from the start would scan everything downstream.
    auto returnsToSharedHeader = [&](uint32_t start, const BasicBlock &header, const BasicBlock &latch) {
        if (start >= blocks.size() || header.dwBlockId >= blocks.size())
            return false;
        // The forward search prunes the latch and sub-header blocks on pop, including the start
        // itself; a reversed search from the header would otherwise "find" them as predecessors.
        if (start == latch.dwBlockId || start < header.dwBlockId)
            return false;
        sharedHeaderMarks.Begin(blocks.size());
        std::vector<uint32_t> pending{header.dwBlockId};
        while (!pending.empty()) {
            Fission::CheckDecompileDeadline();
            const uint32_t current = pending.back();
            pending.pop_back();
            if (current >= blocks.size() || sharedHeaderMarks.Seen(current) || current == latch.dwBlockId)
                continue;
            if (current != header.dwBlockId && current < header.dwBlockId)
                continue;
            sharedHeaderMarks.Mark(current);
            for (const uint32_t prev : blocks[current].predecessors) {
                if (prev == start)
                    return true;
                pending.push_back(prev);
            }
        }
        return false;
    };

    // a way out that only ever returns is a return inside the loop, not where the loop ends
    const auto onlyReturnsFrom = [&](uint32_t start, const std::vector<uint8_t> &body) {
        std::vector<uint8_t> seen(blocks.size(), 0);
        std::vector<uint32_t> pending{start};
        for (size_t steps = 0; !pending.empty(); ++steps) {
            const uint32_t id = pending.back();
            pending.pop_back();
            if (id >= blocks.size() || body[id] || steps > 4096)
                return false;
            if (seen[id])
                continue;
            seen[id] = 1;
            for (const uint32_t succ : blocks[id].successors)
                if (succ < blocks.size() && dominates(succ, id) && !dominates(start, succ))
                    return false;
            pending.insert(pending.end(), blocks[id].successors.begin(), blocks[id].successors.end());
        }
        return true;
    };

    // a body laid out past its latch leaves where its one way out of the natural loop goes
    const auto naturalSoleExit = [&](const BasicBlock &latch, const BasicBlock &header) -> std::optional<uint32_t> {
        std::vector<uint8_t> body(blocks.size(), 0);
        std::vector<uint32_t> pending{latch.dwBlockId};
        body[header.dwBlockId] = 1;
        body[latch.dwBlockId] = 1;
        while (!pending.empty()) {
            const uint32_t id = pending.back();
            pending.pop_back();
            for (const uint32_t pred : blocks[id].predecessors)
                if (pred < blocks.size() && !body[pred] && dominates(header.dwBlockId, pred)) {
                    body[pred] = 1;
                    pending.push_back(pred);
                }
        }
        std::optional<uint32_t> sole;
        bool several = false;
        for (uint32_t id = 0; id < blocks.size() && !several; ++id)
            if (body[id])
                for (const uint32_t succ : blocks[id].successors)
                    if (succ < blocks.size() && !body[succ]) {
                        several = sole && *sole != succ;
                        sole = succ;
                    }
        return sole && !several && !onlyReturnsFrom(*sole, body) ? sole : std::nullopt;
    };

    const bool irreducible = Irreducible(blocks, dominates);
    VisitMarks loopMarks;
    int64_t markedLoop = -1;
    // whether `id` lies on a cycle through `header` made of blocks the header dominates
    const auto inNaturalLoop = [&](uint32_t id, const BasicBlock &header) {
        if (markedLoop != static_cast<int64_t>(header.dwBlockId)) {
            markedLoop = static_cast<int64_t>(header.dwBlockId);
            loopMarks.Begin(blocks.size());
            loopMarks.Mark(header.dwBlockId);
            std::vector<uint32_t> pending{header.dwBlockId};
            while (!pending.empty()) {
                const uint32_t current = pending.back();
                pending.pop_back();
                for (const uint32_t pred : blocks[current].predecessors)
                    if (pred < blocks.size() && !loopMarks.Seen(pred) && dominates(header.dwBlockId, pred)) {
                        loopMarks.Mark(pred);
                        pending.push_back(pred);
                    }
            }
        }
        return loopMarks.Seen(id);
    };

    std::vector<uint8_t> loopHeaderCandidate(blocks.size(), 0);
    for (const BasicBlock &block : blocks)
        for (const uint32_t succ : block.successors)
            if (succ < blocks.size() && dominates(succ, block.dwBlockId))
                loopHeaderCandidate[succ] = 1;
    // A break can bypass an otherwise predecessor-free back-edge in `while true`.
    for (BasicBlock &blk : blocks) {
        if (blk.bType != BlockType::Continue)
            continue;
        if (blk.bTerminator != BlockTerminator::Unconditional)
            continue;
        if (!blk.lpTail || blk.lpTail->operation != LiftedOperation::JUMP)
            continue;

        int32_t jmpOff = GetJumpOffset(blk.lpTail);
        if (jmpOff >= 0)
            continue;

        LiftedInstruction *targetInst = blk.lpTail + jmpOff;
        // Jump targets are block leaders; the index answers in O(1). The scan below is a
        // fallback for partitioned blocks the index predates (it never fires in practice).
        int32_t headerId = -1;
        if (targetInst >= firstInstruction) {
            const size_t leaderIndex = static_cast<size_t>(targetInst - firstInstruction);
            if (leaderIndex < blockAtLeader.size())
                headerId = blockAtLeader[leaderIndex];
        }
        if (headerId < 0)
            for (const auto &b : blocks) {
                if (b.lpHead <= targetInst && targetInst <= b.lpTail) {
                    headerId = b.dwBlockId;
                    break;
                }
            }
        if (headerId < 0)
            continue;

        auto &header = blocks[headerId];

        // The x2 shuffle lays blocks out in an arbitrary order and glues them with jumps, so a jump
        // can target a lower-indexed block without being a loop. A natural loop header dominates its
        // latch; anything else is a layout edge that must lift as ordinary control flow.
        if (!dominates(headerId, blk.dwBlockId)) {
            Explain(blk, "structure: backward jump to B{} is a layout edge, not a loop (header does not dominate latch)", headerId);
            // the partition marked every backward jump a continue; the break/continue pass decides this one against real loops
            blk.bType = BlockType::Standard;
            continue;
        }

        // A back-edge into a FORxPREP header belongs to an enclosing while loop. Marking that header
        // as both loop types makes ASTLifter choose WhileLoop and drop the for body.
        const bool headerIsForPrep =
            header.lpTail && (header.lpTail->operation == LiftedOperation::FORNPREP || header.lpTail->operation == LiftedOperation::FORGPREP ||
                              header.lpTail->operation == LiftedOperation::FORGPREP_NEXT || header.lpTail->operation == LiftedOperation::FORGPREP_INEXT);
        if (headerIsForPrep) {
            blk.bType = BlockType::LoopLatch; // still surface the back-edge so the wrapper-detect succeeds
            Explain(blk, "structure: back-edge reaches FORxPREP B{}; keep latch visible without overwriting for-loop kind", headerId);
            Explain(header, "structure: B{} back-edge encloses this for header", blk.dwBlockId);
            continue;
        }

        blk.loopHeader = headerId;
        if (!header.loopLatch)
            header.loopLatch = blk.dwBlockId;
        blk.dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::WhileLoop);
        header.dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::WhileLoop);
        blk.bType = BlockType::LoopLatch;
        Explain(blk, "structure: backward JUMP targets B{}; provisional while latch", headerId);
        Explain(header, "structure: B{} backward JUMP targets this block; provisional while header", blk.dwBlockId);

        // lifting reads the exit as a header successor; only a header that never exits itself takes the post-latch block
        // a successor that returns to the header through a sibling back-edge is still inside a loop
        std::optional<uint32_t> loopExit;
        for (const uint32_t succ : header.successors) {
            if (!reachesBefore(succ, blk.dwBlockId, header.dwBlockId) && !returnsToSharedHeader(succ, header, blk)) {
                loopExit = joinedExit(succ, blk, header);
                break;
            }
        }
        if (!loopExit)
            if (const auto natural = exitAfterLatch(blk, header))
                loopExit = joinedExit(*natural, blk, header);
        if (!loopExit)
            if (const auto sole = naturalSoleExit(blk, header))
                loopExit = joinedExit(*sole, blk, header);
        const auto returnsToHeader = [&](uint32_t exit) {
            if (exit >= blocks.size())
                return false;
            if (exit == header.dwBlockId)
                return true;
            // where every cycle has one entry, a way back that leaves the header's subtree passes an enclosing header
            if (!irreducible) {
                if (dominates(header.dwBlockId, exit))
                    return inNaturalLoop(exit, header);
                if (std::ranges::any_of(blocks[exit].predecessors, [&](uint32_t pred) { return dominates(header.dwBlockId, pred); }))
                    return false;
            }
            const auto outerHeader = [&](uint32_t id) {
                return id != header.dwBlockId && loopHeaderCandidate[id] && dominates(id, header.dwBlockId);
            };
            std::vector<uint8_t> seen(blocks.size(), 0);
            std::queue<uint32_t> pending;
            pending.push(exit);
            seen[exit] = 1;
            while (!pending.empty()) {
                Fission::CheckDecompileDeadline();
                const uint32_t current = pending.front();
                pending.pop();
                if (current == header.dwBlockId)
                    return true;
                if (outerHeader(current))
                    continue;
                for (const uint32_t next : blocks[current].successors)
                    if (next < blocks.size() && !seen[next]) {
                        seen[next] = 1;
                        pending.push(next);
                    }
            }
            return false;
        };
        if (loopExit && returnsToHeader(*loopExit)) {
            Explain(header, "structure: rejected loop exit B{} because it returns to this header", *loopExit);
            loopExit.reset();
        }
        if (!loopExit) {
            std::vector<uint8_t> body(blocks.size(), 0);
            std::vector<uint32_t> pending{blk.dwBlockId};
            body[header.dwBlockId] = 1;
            body[blk.dwBlockId] = 1;
            while (!pending.empty()) {
                const uint32_t id = pending.back();
                pending.pop_back();
                for (const uint32_t pred : blocks[id].predecessors)
                    if (pred < blocks.size() && !body[pred] && dominates(header.dwBlockId, pred)) {
                        body[pred] = 1;
                        pending.push_back(pred);
                    }
            }
            std::optional<uint32_t> sole;
            bool several = false;
            for (uint32_t id = 0; id < blocks.size() && !several; ++id)
                if (body[id])
                    for (const uint32_t exit : blocks[id].successors)
                        if (exit < blocks.size() && !body[exit] && !returnsToHeader(exit) && !onlyReturnsFrom(exit, body)) {
                            if (sole && *sole != exit)
                                several = true;
                            else
                                sole = exit;
                        }
            if (sole && !several) {
                loopExit = joinedExit(*sole, blk, header);
                Explain(header, "structure: recovered real exit B{} leaving this loop", *sole);
            }
        }
        if (loopExit.has_value()) {
            blk.loopExit = loopExit.value();
            if (!header.loopExit)
                header.loopExit = loopExit.value();
            Explain(blk, "structure: B{} chosen as provisional loop exit; header successor cannot reach latch B{}", *loopExit, blk.dwBlockId);
            Explain(header, "structure: B{} chosen as provisional loop exit; it cannot reach latch B{}", *loopExit, blk.dwBlockId);
        } else {
            Explain(header, "structure: no header successor escapes latch B{}; loop considered infinite", blk.dwBlockId);
        }
    }

    // a backward test whose target does not dominate it closes no loop: a relaid body jumping back to its latch is a branch
    for (BasicBlock &block : blocks)
        if (block.bType == BlockType::LoopLatch && block.bTerminator == BlockTerminator::Conditional && block.lpTail &&
            block.lpTail->operation == LiftedOperation::JUMPXEQK &&
            std::ranges::none_of(block.successors, [&](uint32_t succ) { return succ == block.dwBlockId || dominates(succ, block.dwBlockId); })) {
            block.bType = BlockType::IfHeader;
            Explain(block, "structure: backward test reaches no dominating block; conditional header, not latch");
        }

    for (BasicBlock &block : blocks) {
        if (block.bType == BlockType::Dead || block.bType == BlockType::Error)
            continue;

        for (uint32_t succ : block.successors) {
            if (succ == block.dwBlockId || dominates(succ, block.dwBlockId)) {
                if (blocks[succ].bType != BlockType::LoopHeader && blocks[succ].bType != BlockType::Break && blocks[succ].bType != BlockType::Continue)
                    blocks[succ].bType = BlockType::LoopHeader;

                Explain(blocks[succ], "structure: B{} -> B{} is back-edge because B{} dominates B{}", block.dwBlockId, succ, succ, block.dwBlockId);

                if (block.bType != BlockType::Return && block.bType != BlockType::Break) {
                    block.bType = BlockType::LoopLatch;
                    Explain(block, "structure: edge to dominating B{} makes this block a loop latch", succ);
                }
            }
        }
    }

    for (BasicBlock &block : blocks) {
        if (block.bType == BlockType::IfHeader) {
            for (int32_t pred : block.predecessors) {
                if (dominates(block.dwBlockId, pred)) {
                    block.bType = BlockType::LoopHeader;
                    Explain(block, "structure: conditional block dominates predecessor B{}; classify as loop header", pred);
                    break;
                }
            }
        }
    }

    // An unconditional self-jump represents a fused infinite-while header, body, and latch.
    for (BasicBlock &block : blocks) {
        if (block.bTerminator != BlockTerminator::Unconditional)
            continue;
        bool selfLoops = false;
        for (uint32_t succ : block.successors)
            if (succ == block.dwBlockId) {
                selfLoops = true;
                break;
            }
        if (!selfLoops)
            continue;

        block.bType = BlockType::LoopHeader;
        block.loopHeader = block.dwBlockId;
        block.loopLatch = block.dwBlockId;
        block.dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::WhileLoop);
        Explain(block, "structure: unconditional self-edge forms infinite while header and latch");
        for (uint32_t succ : block.successors)
            if (succ != block.dwBlockId) {
                block.loopExit = succ;
                Explain(block, "structure: non-self successor B{} is infinite-loop exit", succ);
                break;
            }
    }

    // FOR loops pair a FORxPREP header with a FORxLOOP latch.
    for (BasicBlock &block : blocks) {
        if (block.bType != BlockType::LoopHeader)
            continue;

        // Optimized bytecode can place start, limit, and step loads before the FORxPREP terminator.
        if (block.lpTail->operation != LiftedOperation::FORNPREP && block.lpTail->operation != LiftedOperation::FORGPREP_INEXT &&
            block.lpTail->operation != LiftedOperation::FORGPREP && block.lpTail->operation != LiftedOperation::FORGPREP_NEXT)
            continue; // not supported by this pass.

        for (uint32_t succId : block.successors) {
            // Opcode pairing determines this relation without a dominance test.

            auto &successor = blocks.at(succId);
            if (successor.lpTail != successor.lpHead ||
                (successor.lpTail->operation != LiftedOperation::FORNLOOP && successor.lpTail->operation != LiftedOperation::FORGLOOP))
                continue; // not target
            // A threaded exit can reach an enclosing loop's latch; only the latch of this loop's registers pairs.
            if (successor.lpTail->operands.empty() || block.lpTail->operands.empty() ||
                successor.lpTail->operands[0].value.reg != block.lpTail->operands[0].value.reg)
                continue;

            auto loopFlag = LoopBlockFlags::WhileLoop;

            auto checkTarget = block.lpTail;

            if (checkTarget->operation == LiftedOperation::FORGPREP_INEXT) {
                loopFlag = LoopBlockFlags::ForGeneralLoop_Indexed;
            } else if (checkTarget->operation == LiftedOperation::FORGPREP_NEXT) {
                loopFlag = LoopBlockFlags::ForGeneralLoop_Pairs;
            } else if (checkTarget->operation == LiftedOperation::FORGPREP) {
                loopFlag = LoopBlockFlags::ForGeneralLoop;
            } else if (checkTarget->operation == LiftedOperation::FORNPREP) {
                loopFlag = LoopBlockFlags::ForNumericLoop;
            }

            if (loopFlag != LoopBlockFlags::WhileLoop) {
                successor.loopHeader = block.dwBlockId;
                block.loopLatch = successor.dwBlockId;
                block.dwBlockFlags |= static_cast<uint32_t>(loopFlag);
                successor.dwBlockFlags |= static_cast<uint32_t>(loopFlag);

                if (const auto natural = exitAfterLatch(successor, block)) {
                    block.loopExit = joinedExit(*natural, successor, block);
                    successor.loopExit = block.loopExit;
                }
            }
        }

        // An unconditional break can prune the FORxLOOP latch. Recover the loop from FORxPREP's exit
        // target before an enclosing back-edge can misclassify the header.
        constexpr uint32_t kForMaskFP = static_cast<uint32_t>(LoopBlockFlags::ForNumericLoop) | static_cast<uint32_t>(LoopBlockFlags::ForGeneralLoop) |
                                        static_cast<uint32_t>(LoopBlockFlags::ForGeneralLoop_Pairs) |
                                        static_cast<uint32_t>(LoopBlockFlags::ForGeneralLoop_Indexed);
        if ((block.dwBlockFlags & kForMaskFP) == 0 && !block.lpTail->operands.empty()) {
            const int baseReg = block.lpTail->operands[0].value.reg;
            const int32_t headerIdx = block.lpTail->instructionIndex;
            const LiftedOperation wantLoop = (block.lpTail->operation == LiftedOperation::FORNPREP) ? LiftedOperation::FORNLOOP : LiftedOperation::FORGLOOP;
            const auto loopFlag = (block.lpTail->operation == LiftedOperation::FORGPREP_INEXT)  ? LoopBlockFlags::ForGeneralLoop_Indexed
                                  : (block.lpTail->operation == LiftedOperation::FORGPREP_NEXT) ? LoopBlockFlags::ForGeneralLoop_Pairs
                                  : (block.lpTail->operation == LiftedOperation::FORGPREP)      ? LoopBlockFlags::ForGeneralLoop
                                                                                                : LoopBlockFlags::ForNumericLoop;
            BasicBlock *latch = nullptr;
            BasicBlock *deadLatch = nullptr;
            for (BasicBlock &cand : blocks) {
                if (!cand.lpTail || cand.lpTail->operation != wantLoop || cand.lpTail->operands.empty())
                    continue;
                if (cand.lpTail->operands[0].value.reg != baseReg)
                    continue;
                if (cand.bType == BlockType::Dead || cand.bType == BlockType::Error) {
                    // A loop whose body always breaks leaves its FOR*LOOP unreachable and pruned,
                    // but the prep still has a body and exit; pair it so the loop keeps its body.
                    if (block.successors.size() == 2 && cand.lpTail + GetJumpOffset(cand.lpTail) == block.lpTail)
                        deadLatch = &cand;
                    continue;
                }
                // the link pass already paired a shuffled latch that sits before its prep
                if (cand.loopHeader == block.dwBlockId) {
                    latch = &cand;
                    break;
                }
                if (cand.lpTail->instructionIndex <= headerIdx)
                    continue;
                // A closer FOR*PREP whose back-edge lands on this latch owns it; do not steal
                // another numeric loop's latch when this prep's own latch was pruned or moved.
                const bool ownedByAnotherPrep = std::ranges::any_of(blocks, [&](const BasicBlock &other) {
                    if (other.dwBlockId == block.dwBlockId || !other.lpTail || other.lpTail->operands.empty() ||
                        other.lpTail->operands[0].value.reg != baseReg || other.lpTail->instructionIndex <= headerIdx ||
                        other.lpTail->instructionIndex >= cand.lpTail->instructionIndex)
                        return false;
                    const bool prep = wantLoop == LiftedOperation::FORNLOOP ? other.lpTail->operation == LiftedOperation::FORNPREP
                                                                             : other.lpTail->operation == LiftedOperation::FORGPREP ||
                                                                                   other.lpTail->operation == LiftedOperation::FORGPREP_NEXT ||
                                                                                   other.lpTail->operation == LiftedOperation::FORGPREP_INEXT;
                    return prep && std::ranges::contains(cand.successors, other.dwBlockId);
                });
                if (ownedByAnotherPrep)
                    continue;
                if (!latch || cand.lpTail->instructionIndex < latch->lpTail->instructionIndex)
                    latch = &cand; // nearest FOR*LOOP after this prep with matching base register
            }
            if (!latch)
                latch = deadLatch;
            if (latch) {
                latch->loopHeader = block.dwBlockId;
                block.loopLatch = latch->dwBlockId;
                block.dwBlockFlags |= static_cast<uint32_t>(loopFlag);
                latch->dwBlockFlags |= static_cast<uint32_t>(loopFlag);
                // Resolve loop fallthrough from the latch during lifting.
            }
        }
    }

    for (BasicBlock &block : blocks) {
        if (block.bType != BlockType::LoopLatch)
            continue; // we only need loop latches to fix the determination and mark the loop type.

        // Do not reclassify FORNLOOP or FORGLOOP latches as repeat-until.
        constexpr uint32_t kForLoopMask = static_cast<uint32_t>(LoopBlockFlags::ForNumericLoop) | static_cast<uint32_t>(LoopBlockFlags::ForGeneralLoop) |
                                          static_cast<uint32_t>(LoopBlockFlags::ForGeneralLoop_Pairs) |
                                          static_cast<uint32_t>(LoopBlockFlags::ForGeneralLoop_Indexed);
        if ((block.dwBlockFlags & kForLoopMask) != 0)
            continue;

        for (uint32_t succ : block.successors) {
            if (succ == block.dwBlockId || dominates(succ, block.dwBlockId)) {
                auto &successor = blocks.at(succ);
                const bool innermostLatch = !successor.loopLatch || block.lpTail->instructionIndex < blocks[*successor.loopLatch].lpTail->instructionIndex;
                // A separate back-edge into a for header belongs to an enclosing infinite while loop.
                if ((successor.dwBlockFlags & kForLoopMask) != 0) {
                    uint32_t enclosing = UINT32_MAX;
                    for (const uint32_t predId : successor.predecessors) {
                        if (predId != block.dwBlockId && predId < blocks.size() && blocks[predId].bType == BlockType::LoopHeader &&
                            blocks[predId].loopLatch.has_value() && dominates(predId, block.dwBlockId)) {
                            enclosing = predId;
                            break;
                        }
                    }
                    if (enclosing != UINT32_MAX && block.lpTail && block.lpTail->operation == LiftedOperation::JUMP) {
                        // A peeled header copy may be chained into the edge block; once the back-edge
                        // targets the real header again, strip the duplicate suffix so the header runs once.
                        if (block.predecessors.size() == 1 && block.predecessors.front() < blocks.size()) {
                            auto &pred = blocks[block.predecessors.front()];
                            const auto &target = blocks[enclosing];
                            if (pred.lpHead && pred.lpTail && target.lpHead && target.lpTail &&
                                pred.successors.size() == 1 && pred.bTerminator == BlockTerminator::Fallthrough) {
                                std::vector<LiftedInstruction *> predOps, targetOps;
                                for (auto *inst = pred.lpHead; inst <= pred.lpTail; ++inst)
                                    if (inst->operation != LiftedOperation::NOP)
                                        predOps.push_back(inst);
                                for (auto *inst = target.lpHead; inst <= target.lpTail; ++inst)
                                    if (inst->operation != LiftedOperation::NOP)
                                        targetOps.push_back(inst);
                                const auto same = [](const LiftedInstruction &a, const LiftedInstruction &b) {
                                    if (a.operation != b.operation || a.operands.size() != b.operands.size())
                                        return false;
                                    for (size_t k = 0; k < a.operands.size(); ++k) {
                                        const auto &x = a.operands[k], &y = b.operands[k];
                                        if (x.type != y.type)
                                            return false;
                                        if (x.type == LiftedOperandType::Register) {
                                            if (x.value.reg != y.value.reg)
                                                return false;
                                        } else if (x.type == LiftedOperandType::ImmediateBool) {
                                            if (x.value.imm.b != y.value.imm.b)
                                                return false;
                                        } else if (x.type != LiftedOperandType::ImmediateNil) {
                                            if (x.value.imm.u != y.value.imm.u)
                                                return false;
                                        }
                                    }
                                    return true;
                                };
                                bool copiedHeader = !targetOps.empty() && predOps.size() >= targetOps.size();
                                if (copiedHeader) {
                                    const size_t offset = predOps.size() - targetOps.size();
                                    for (size_t k = 0; k < targetOps.size() && copiedHeader; ++k)
                                        copiedHeader = same(*predOps[offset + k], *targetOps[k]);
                                }
                                if (copiedHeader) {
                                    for (size_t k = predOps.size() - targetOps.size(); k < predOps.size(); ++k) {
                                        predOps[k]->operation = LiftedOperation::NOP;
                                        predOps[k]->operands.clear();
                                    }
                                }
                            }
                        }
                        const auto pc = static_cast<int32_t>(block.lpTail - func.lpLiftedFunction->instructions.data());
                        const auto targetPc = static_cast<int32_t>(blocks[enclosing].lpHead - func.lpLiftedFunction->instructions.data());
                        const auto jump = *JumpOperand(block.lpTail->operation);
                        block.lpTail->operands[jump.first].value.imm.n = targetPc - pc - jump.second;
                        std::erase(successor.predecessors, block.dwBlockId);
                        if (std::ranges::find(blocks[enclosing].predecessors, block.dwBlockId) == blocks[enclosing].predecessors.end())
                            blocks[enclosing].predecessors.push_back(block.dwBlockId);
                        if (!block.successors.empty())
                            block.successors.front() = enclosing;
                        Explain(block, "structure: back-edge to for header B{} redirected to enclosing header B{}", successor.dwBlockId, enclosing);
                        continue;
                    }
                    Explain(block, "structure: back-edge to for header B{} belongs to enclosing loop; do not replace for metadata", successor.dwBlockId);
                    continue;
                }

                // A back-edge through an inner loop exit belongs to an enclosing loop.
                if (successor.loopLatch && successor.loopExit && *successor.loopLatch != block.dwBlockId &&
                    blocks[*successor.loopLatch].lpTail->instructionIndex < block.lpTail->instructionIndex && dominates(*successor.loopExit, block.dwBlockId) &&
                    !dominates(*successor.loopExit, *successor.loopLatch)) {
                    block.loopHeader = successor.dwBlockId;
                    Explain(
                        block, "structure: back-edge reaches B{} through inner-loop exit B{}; preserve inner latch B{} and treat this as enclosing loop edge",
                        successor.dwBlockId, *successor.loopExit, *successor.loopLatch
                    );
                    Explain(
                        successor, "structure: B{} is enclosing back-edge through inner-loop exit B{}; primary latch remains nearer B{}", block.dwBlockId,
                        *successor.loopExit, *successor.loopLatch
                    );
                    continue;
                }
                // conditional jump.

                auto targetInstruction = block.lpTail + GetJumpOffset(block.lpTail);
                if (block.lpTail->operation == LiftedOperation::JUMP) {
                    BasicBlock *conditionalLatch = nullptr;
                    uint32_t conditionalExit = 0;
                    bool cleanBridge = true;
                    for (auto *instruction = block.lpHead; instruction && instruction < block.lpTail; ++instruction)
                        if (instruction->operation != LiftedOperation::NOP && instruction->operation != LiftedOperation::PHI) {
                            cleanBridge = false;
                            break;
                        }
                    for (const uint32_t predId : block.predecessors) {
                        if (!cleanBridge || block.predecessors.size() != 1)
                            break;
                        if (predId >= blocks.size())
                            continue;
                        auto &pred = blocks[predId];
                        if (pred.bTerminator != BlockTerminator::Conditional || pred.successors.size() != 2 || pred.loopLatch.has_value() ||
                            !dominates(successor.dwBlockId, predId))
                            continue;
                        const auto back = std::find(pred.successors.begin(), pred.successors.end(), block.dwBlockId);
                        if (back == pred.successors.end())
                            continue;
                        const uint32_t other = pred.successors[0] == block.dwBlockId ? pred.successors[1] : pred.successors[0];
                        const bool bodyCallBeforeTest = std::any_of(successor.lpHead, successor.lpTail, [](const LiftedInstruction &inst) {
                            return (inst.operation == LiftedOperation::CALL || inst.operation == LiftedOperation::CALLFB) && inst.operands.size() > 2 &&
                                   inst.operands[2].value.imm.n == 1;
                        });
                        // overwriting a register live into the header is an assignment, which no while condition holds
                        const bool headerAssigns = [&] {
                            std::set<int32_t> liveIn, written;
                            for (auto *inst = successor.lpHead; inst && inst < successor.lpTail; ++inst) {
                                std::vector<int32_t> writes;
                                for (size_t idx = 0; idx < inst->operands.size(); ++idx) {
                                    if (inst->operands[idx].type != LiftedOperandType::Register)
                                        continue;
                                    const int32_t reg = inst->operands[idx].value.reg;
                                    const AccessType access = SSABuilder::GetRegisterAccess(*inst, idx);
                                    if ((access == AccessType::Read || access == AccessType::ReadWrite) && !written.contains(reg))
                                        liveIn.insert(reg);
                                    if (access == AccessType::Write || access == AccessType::ReadWrite)
                                        writes.push_back(reg);
                                }
                                for (const int reg : SSABuilder::GetImplicitDefinitions(*inst))
                                    writes.push_back(reg);
                                for (const int32_t reg : writes) {
                                    if (liveIn.contains(reg))
                                        return true;
                                    written.insert(reg);
                                }
                            }
                            return false;
                        }();
                        if (!bodyCallBeforeTest && !headerAssigns &&
                            std::find(successor.successors.begin(), successor.successors.end(), other) != successor.successors.end())
                            continue;
                        if (reachesBefore(other, block.dwBlockId, successor.dwBlockId))
                            continue;
                        conditionalLatch = &pred;
                        conditionalExit = other;
                        Explain(
                            block, "structure: candidate repeat bridge; conditional B{} selects back-edge B{} versus exit B{}", pred.dwBlockId, block.dwBlockId,
                            other
                        );
                        break;
                    }

                    // A header arm that returns is evidence against a repeat only when the latch can be
                    // the loop test. `repeat <body> until <constant>` folds to the body plus a fixed
                    // exit: the latch only loads the constant and branches, so it cannot be a while
                    // test, and the header's conditional is the body's own guard. Rejecting that turns
                    // the repeat into a `while` whose condition is the guard.
                    const bool latchTestsConstant = [&] {
                        if (!conditionalLatch || !conditionalLatch->lpTail)
                            return false;
                        const auto *tail = conditionalLatch->lpTail;
                        if ((tail->operation != LiftedOperation::JUMPIF && tail->operation != LiftedOperation::JUMPIFNOT) || tail->operands.empty() ||
                            tail->operands[0].type != LiftedOperandType::Register)
                            return false;
                        for (const LiftedInstruction *inst = conditionalLatch->lpHead; inst && inst < tail; ++inst) {
                            if (inst->operation == LiftedOperation::NOP || inst->operation == LiftedOperation::PHI)
                                continue;
                            return inst->operation == LiftedOperation::LOAD && inst->operands.size() >= 2 &&
                                   inst->operands[0].type == LiftedOperandType::Register && inst->operands[0].value.reg == tail->operands[0].value.reg &&
                                   inst->operands[1].type == LiftedOperandType::ImmediateBool;
                        }
                        return false;
                    }();
                    // A repeat that ends its enclosing loop body exits into that loop's latch (or
                    // continue target) and guards its own early return: `repeat if c then return end
                    // ... until d` is the last statement of the outer body. The header conditional is
                    // then the body's guard, not a while test, so the return arm is no evidence
                    // against the repeat.
                    const bool guardThenLatchExitsEnclosingLoop = [&] {
                        if (!conditionalLatch || conditionalExit >= blocks.size() || successor.successors.size() != 2)
                            return false;
                        const auto exitType = blocks[conditionalExit].bType;
                        if (exitType != BlockType::LoopLatch && exitType != BlockType::Continue)
                            return false;
                        if (std::find(successor.successors.begin(), successor.successors.end(), conditionalLatch->dwBlockId) == successor.successors.end())
                            return false;
                        const uint32_t otherArm = successor.successors[0] == conditionalLatch->dwBlockId ? successor.successors[1] : successor.successors[0];
                        return otherArm < blocks.size() && blocks[otherArm].bType == BlockType::Return;
                    }();
                    if (conditionalLatch && successor.bTerminator == BlockTerminator::Conditional && !latchTestsConstant && !guardThenLatchExitsEnclosingLoop)
                        for (const uint32_t headerSucc : successor.successors) {
                            if (headerSucc == conditionalExit)
                                continue;
                            bool reachesReturn = false;
                            repeatArmMarks.Begin(blocks.size());
                            std::queue<uint32_t> pending;
                            pending.push(headerSucc);
                            while (!pending.empty()) {
                                const uint32_t current = pending.front();
                                pending.pop();
                                if (current >= blocks.size() || current == block.dwBlockId || current == successor.dwBlockId || current == conditionalExit ||
                                    repeatArmMarks.Seen(current))
                                    continue;
                                repeatArmMarks.Mark(current);
                                if (blocks[current].bType == BlockType::Return) {
                                    reachesReturn = true;
                                    break;
                                }
                                for (const uint32_t next : blocks[current].successors)
                                    pending.push(next);
                            }
                            if (reachesReturn) {
                                Explain(
                                    block, "structure: reject repeat candidate B{}; header arm B{} reaches return without passing latch B{} or exit B{}",
                                    conditionalLatch->dwBlockId, headerSucc, block.dwBlockId, conditionalExit
                                );
                                conditionalLatch = nullptr;
                                break;
                            }
                        }

                    if (conditionalLatch && conditionalExit < blocks.size() && blocks[conditionalExit].bTerminator == BlockTerminator::Unconditional &&
                        blocks[conditionalExit].lpTail && blocks[conditionalExit].lpTail->operation == LiftedOperation::JUMP &&
                        GetJumpOffset(blocks[conditionalExit].lpTail) > 0) {
                        Explain(
                            block, "structure: reject repeat candidate B{}; proposed exit B{} is forward-jump bridge", conditionalLatch->dwBlockId,
                            conditionalExit
                        );
                        conditionalLatch = nullptr;
                    }

                    if (conditionalLatch && successor.bTerminator == BlockTerminator::Conditional && successor.loopLatch &&
                        *successor.loopLatch != block.dwBlockId &&
                        (successor.dwBlockFlags & static_cast<uint32_t>(LoopBlockFlags::RepeatUntilLoop)) != 0) {
                        Explain(block, "structure: conditional B{} before bridge B{} trails an inner repeat header B{}; keep inner latch B{}",
                                conditionalLatch->dwBlockId, block.dwBlockId, successor.dwBlockId, *successor.loopLatch);
                        conditionalLatch = nullptr;
                    }

                    if (conditionalLatch) {
                        successor.dwBlockFlags &= ~static_cast<uint32_t>(LoopBlockFlags::WhileLoop);
                        successor.dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::RepeatUntilLoop);
                        successor.loopLatch = conditionalLatch->dwBlockId;
                        successor.loopExit = conditionalExit;
                        conditionalLatch->bType = BlockType::LoopLatch;
                        conditionalLatch->dwBlockFlags &= ~static_cast<uint32_t>(LoopBlockFlags::WhileLoop);
                        conditionalLatch->dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::RepeatUntilLoop);
                        conditionalLatch->loopHeader = successor.dwBlockId;
                        conditionalLatch->loopExit = conditionalExit;
                        block.dwBlockFlags &= ~(static_cast<uint32_t>(LoopBlockFlags::WhileLoop) | static_cast<uint32_t>(LoopBlockFlags::RepeatUntilLoop));
                        block.loopExit.reset();
                        block.bType = BlockType::Continue;
                        Explain(
                            successor, "structure: conditional B{} before bridge B{} proves repeat-until; latch B{}, exit B{}", conditionalLatch->dwBlockId,
                            block.dwBlockId, conditionalLatch->dwBlockId, conditionalExit
                        );
                        Explain(
                            *conditionalLatch, "structure: repeat condition exits to B{} and otherwise returns to header B{}", conditionalExit,
                            successor.dwBlockId
                        );
                        Explain(
                            block, "structure: bridge into B{} demoted to continue after repeat latch moved to B{}", successor.dwBlockId,
                            conditionalLatch->dwBlockId
                        );
                        continue;
                    }

                    // A repeat condition falls through to its latch; a while condition jumps there.
                    bool isRepeatUntil = false;
                    if (successor.bTerminator == BlockTerminator::Conditional && successor.successors.size() == 2) {
                        const auto direct = std::find(successor.successors.begin(), successor.successors.end(), block.dwBlockId);
                        if (direct != successor.successors.end()) {
                            const uint32_t other = successor.successors[0] == block.dwBlockId ? successor.successors[1] : successor.successors[0];
                            isRepeatUntil = successor.ifStatementFalse == block.dwBlockId && other != block.dwBlockId &&
                                            !reachesBefore(other, block.dwBlockId, successor.dwBlockId);
                        }
                    }

                    if (innermostLatch)
                        successor.loopLatch = block.dwBlockId;
                    block.loopHeader = successor.dwBlockId;
                    if (isRepeatUntil) {
                        block.dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::RepeatUntilLoop);
                        successor.dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::RepeatUntilLoop);
                        Explain(block, "structure: header B{} branches directly to this latch; classify repeat-until", successor.dwBlockId);
                        Explain(successor, "structure: conditional header reaches latch B{} directly; classify repeat-until", block.dwBlockId);
                    } else {
                        block.dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::WhileLoop);
                        successor.dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::WhileLoop);
                        Explain(block, "structure: no post-body conditional proved repeat; retain while classification for header B{}", successor.dwBlockId);
                        Explain(successor, "structure: back-edge B{} lacks repeat proof; retain while classification", block.dwBlockId);
                    }
                } else {
                    if ((successor.dwBlockFlags & (static_cast<uint32_t>(LoopBlockFlags::WhileLoop) | static_cast<uint32_t>(LoopBlockFlags::RepeatUntilLoop))) != 0) {
                        if (innermostLatch)
                            successor.loopLatch = block.dwBlockId;
                        block.loopHeader = successor.dwBlockId;
                        continue;
                    }
                    auto lpPreHead = targetInstruction;
                    if (lpPreHead->operation == LiftedOperation::FORNPREP || lpPreHead->operation == LiftedOperation::FORGPREP ||
                        lpPreHead->operation == LiftedOperation::FORGPREP_NEXT || lpPreHead->operation == LiftedOperation::FORGPREP_INEXT) {
                        auto flags = LoopBlockFlags::WhileLoop;
                        if (lpPreHead->operation == LiftedOperation::FORGPREP_INEXT) {
                            flags = LoopBlockFlags::ForGeneralLoop_Indexed;
                        } else if (lpPreHead->operation == LiftedOperation::FORGPREP_NEXT) {
                            flags = LoopBlockFlags::ForGeneralLoop_Pairs;
                        } else if (lpPreHead->operation == LiftedOperation::FORGPREP) {
                            flags = LoopBlockFlags::ForGeneralLoop;
                        } else if (lpPreHead->operation == LiftedOperation::FORNPREP) {
                            flags = LoopBlockFlags::ForNumericLoop;
                        }

                        ASSERT(flags != LoopBlockFlags::WhileLoop, "Impossible.");

                        successor.loopLatch = block.dwBlockId;
                        block.loopHeader = successor.dwBlockId;
                        block.dwBlockFlags |= static_cast<uint32_t>(flags);
                        successor.dwBlockFlags |= static_cast<uint32_t>(flags);
                    } else {
                        const bool exitRepeats = block.ifStatementFalse.has_value() && block.ifStatementFalse.value() < blocks.size() &&
                                                blocks[block.ifStatementFalse.value()].bType == BlockType::LoopLatch;
                        successor.loopLatch = block.dwBlockId;
                        block.loopHeader = successor.dwBlockId;
                        if (exitRepeats) {
                            block.dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::WhileLoop);
                            successor.dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::WhileLoop);
                        } else {
                            block.dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::RepeatUntilLoop);
                            successor.dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::RepeatUntilLoop);
                        }
                    }
                }

                // A repeat-until latch stores its exit in the false branch.
                bool isRepeatUntil = (block.dwBlockFlags & LoopBlockFlags::RepeatUntilLoop) == LoopBlockFlags::RepeatUntilLoop;
                if (isRepeatUntil) {
                    // Condition stored in the latch.
                    if (block.ifStatementFalse.has_value()) {
                        block.loopExit = block.ifStatementFalse.value();
                        successor.loopExit = block.ifStatementFalse.value();
                    } else {
                        // Condition stored in the header; its non-latch successor is the exit.
                        size_t backEdges = 0;
                        for (uint32_t pred : successor.predecessors)
                            backEdges += pred < blocks.size() && blocks[pred].bType == BlockType::LoopLatch;
                        for (auto headerSucc : successor.successors) {
                            if (headerSucc != block.dwBlockId) {
                                if (backEdges > 1 || blocks.at(headerSucc).bType == BlockType::Return) {
                                    block.loopExit = headerSucc;
                                    if (innermostLatch || successor.bTerminator == BlockTerminator::Conditional)
                                        successor.loopExit = headerSucc;
                                }
                                break;
                            }
                        }
                        // Compound condition stored in body blocks.
                        if (!block.loopExit.has_value()) {
                            for (auto &b : blocks) {
                                if (b.dwBlockId == successor.dwBlockId || b.dwBlockId == block.dwBlockId)
                                    continue;
                                if (b.bType == BlockType::Return) {
                                    block.loopExit = b.dwBlockId;
                                    successor.loopExit = b.dwBlockId;
                                    break;
                                }
                            }
                        }
                    }
                } else {
                    if (!successor.ifStatementFalse && !successor.ifStatementTrue) {
                        // threading can leave a header without its own test; the loop still ends where its one way out goes
                        if (!block.loopExit && !successor.loopExit && block.lpTail->operation == LiftedOperation::JUMP)
                            if (const auto sole = naturalSoleExit(block, successor)) {
                                block.loopExit = joinedExit(*sole, block, successor);
                                if (successor.loopLatch == block.dwBlockId)
                                    successor.loopExit = block.loopExit;
                            }
                        continue;
                    }

                    // Nested repeats can share a header; preserve the first repeat's exit.
                    if ((successor.dwBlockFlags & LoopBlockFlags::RepeatUntilLoop) == LoopBlockFlags::RepeatUntilLoop)
                        continue;

                    std::optional<uint32_t> loopExit;
                    std::optional<uint32_t> exitArm;
                    for (const uint32_t succId : successor.successors)
                        if (!reachesBefore(succId, block.dwBlockId, successor.dwBlockId) && !returnsToSharedHeader(succId, successor, block)) {
                            loopExit = joinedExit(succId, block, successor);
                            exitArm = succId;
                            break;
                        }
                    // A `while true` whose first body statement is `if condition then ... break end` reaches the
                    // loop through a header that is that very test, so the arm looks like the loop test. It is not
                    // one: a test's exit arm falls straight out of the loop, while this arm runs its own code and
                    // joins the block after the JUMPBACK, and the body's other `break` joins that same block.
                    // Luau leaves a loop through the instruction after its latch, so take that natural exit; the
                    // arm then lifts as the break it is. Reading it as the exit would strand every other break.
                    if (exitArm && exitArm == loopExit && *exitArm != block.dwBlockId) {
                        const auto &arm = blocks[*exitArm];
                        bool armRunsCode = false;
                        for (const LiftedInstruction *instruction = arm.lpHead; instruction && instruction <= arm.lpTail; ++instruction)
                            if (instruction->operation != LiftedOperation::NOP && instruction->operation != LiftedOperation::JUMP) {
                                armRunsCode = true;
                                break;
                            }
                        const auto natural = exitAfterLatch(block, successor);
                        if (armRunsCode && natural && *natural != *exitArm && reachesBefore(*exitArm, *natural, block.dwBlockId) &&
                            reachesBefore(*exitArm, *natural, successor.dwBlockId)) {
                            Explain(
                                block, "structure: header arm B{} runs code before joining the post-latch block B{}; it is a break arm, not the loop test",
                                *exitArm, *natural
                            );
                            loopExit = joinedExit(*natural, block, successor);
                        }
                    }
                    // `while true do ... if c then return end ... end`: Luau lays a test's exit after the latch, so a
                    // return arm laid out inside the body is a return from within the loop, not its exit.
                    const auto headerRunsCode = [&] {
                        const auto *tail = successor.lpTail;
                        for (const LiftedInstruction *instruction = successor.lpHead; instruction && instruction < tail; ++instruction) {
                            if (instruction->operation == LiftedOperation::NOP || instruction->operation == LiftedOperation::PHI)
                                continue;
                            const bool pureSetup =
                                (instruction->operation == LiftedOperation::LOAD || instruction->operation == LiftedOperation::LOADNJUMP ||
                                 instruction->operation == LiftedOperation::MOVE) && instruction->operands.size() >= 2 &&
                                instruction->operands[0].type == LiftedOperandType::Register &&
                                (instruction->operation == LiftedOperation::MOVE || instruction->operands[1].type != LiftedOperandType::Register);
                            if (pureSetup && tail) {
                                const uint8_t reg = instruction->operands[0].value.reg;
                                if (std::ranges::any_of(tail->operands, [&](const LiftedOperand &operand) {
                                        return operand.type == LiftedOperandType::Register && operand.value.reg == reg;
                                    }))
                                    continue;
                            }
                            return true;
                        }
                        return false;
                    };
                    // a return arm may compute its values across several forward blocks before returning
                    const auto armOnlyReturns = [&](uint32_t start) {
                        boost::unordered_flat_set<uint32_t> seen;
                        for (std::vector<uint32_t> pending{start}; !pending.empty();) {
                            const uint32_t id = pending.back();
                            pending.pop_back();
                            if (id >= blocks.size() || id <= successor.dwBlockId || id >= block.dwBlockId)
                                return false;
                            if (!seen.insert(id).second)
                                continue;
                            if (blocks[id].successors.empty()) {
                                if (blocks[id].bType != BlockType::Return)
                                    return false;
                                continue;
                            }
                            for (const uint32_t next : blocks[id].successors)
                                if (next <= id)
                                    return false;
                                else
                                    pending.push_back(next);
                        }
                        return true;
                    };
                    if (exitArm && exitArm == loopExit && block.lpTail->operation == LiftedOperation::JUMP && armOnlyReturns(*exitArm) &&
                        blocks[*exitArm].lpHead < block.lpHead && headerRunsCode()) {
                        Explain(block, "structure: header arm B{} returns inside the infinite loop; it is not the loop exit", *exitArm);
                        loopExit.reset();
                        block.loopExit.reset();
                        successor.loopExit.reset();
                    }
                    if (!loopExit && block.lpTail->operation == LiftedOperation::JUMP)
                        if (const auto natural = exitAfterLatch(block, successor))
                            loopExit = joinedExit(*natural, block, successor);
                    if (loopExit.has_value()) {
                        block.loopExit = loopExit.value();
                        // a sibling back-edge into a shared header must not overwrite the exit of the latch the header keeps
                        if (successor.loopLatch == block.dwBlockId)
                            successor.loopExit = loopExit.value();
                    }
                }
            }
        }
    }

    for (BasicBlock &header : blocks) {
        if (header.bType != BlockType::LoopHeader || (header.dwBlockFlags & static_cast<uint32_t>(LoopBlockFlags::WhileLoop)) == 0 || !header.loopLatch ||
            !header.loopExit)
            continue;
        if (*header.loopExit >= blocks.size() || blocks[*header.loopExit].bType != BlockType::LoopHeader ||
            !reachesBefore(*header.loopExit, *header.loopLatch, header.dwBlockId))
            continue;
        for (const uint32_t succ : header.successors) {
            if (succ == *header.loopExit || (reachesBefore(succ, *header.loopLatch, header.dwBlockId) && blocks[*header.loopExit].loopExit != succ))
                continue;
            header.loopExit = succ;
            blocks[*header.loopLatch].loopExit = succ;
            break;
        }
    }

    // A rotated or condition-dispatched loop can put its real test inside the body while the
    // header is a user branch or a condition-dispatch block. Any dominated test whose one arm
    // reaches a latch and whose other arm escapes the loop contributes the real loop exit.
    std::vector<std::vector<uint32_t>> latchesByHeader(blocks.size());
    std::vector<uint32_t> conditionalTests;
    for (const auto &candidate : blocks) {
        if (candidate.bType == BlockType::LoopLatch && candidate.loopHeader && *candidate.loopHeader < blocks.size())
            latchesByHeader[*candidate.loopHeader].push_back(candidate.dwBlockId);
        if (candidate.bType != BlockType::Dead && candidate.bTerminator == BlockTerminator::Conditional && candidate.successors.size() == 2)
            conditionalTests.push_back(candidate.dwBlockId);
    }
    std::vector<uint32_t> loopStamp(blocks.size(), 0), latchReachStamp(blocks.size(), 0);
    uint32_t loopEpoch = 0, latchReachEpoch = 0;
    for (BasicBlock &header : blocks) {
        const uint32_t headerId = header.dwBlockId;
        if (header.bType != BlockType::LoopHeader || !header.loopLatch)
            continue;
        if ((header.dwBlockFlags & static_cast<uint32_t>(LoopBlockFlags::ForNumericLoop | LoopBlockFlags::ForGeneralLoop |
                                                          LoopBlockFlags::ForGeneralLoop_Pairs | LoopBlockFlags::ForGeneralLoop_Indexed)) != 0)
            continue;
        if (headerId >= latchesByHeader.size() || latchesByHeader[headerId].empty())
            continue;
        const auto &latches = latchesByHeader[headerId];
        if (++loopEpoch == 0) {
            std::ranges::fill(loopStamp, 0);
            loopEpoch = 1;
        }
        const auto inLoop = [&](uint32_t id) { return id < loopStamp.size() && loopStamp[id] == loopEpoch; };
        loopStamp[headerId] = loopEpoch;
        std::vector<uint32_t> pending = latches;
        while (!pending.empty()) {
            const uint32_t id = pending.back();
            pending.pop_back();
            if (id >= blocks.size() || loopStamp[id] == loopEpoch || !dominates(headerId, id))
                continue;
            loopStamp[id] = loopEpoch;
            for (const uint32_t pred : blocks[id].predecessors)
                if (pred < blocks.size() && loopStamp[pred] != loopEpoch && dominates(headerId, pred))
                    pending.push_back(pred);
        }
        const auto settleExit = [&](uint32_t target) {
            for (int hops = 0; hops < 16 && target < blocks.size(); ++hops) {
                const auto &candidate = blocks[target];
                if (candidate.bType != BlockType::Standard || candidate.successors.size() != 1 || target == headerId || !candidate.lpHead)
                    break;
                bool empty = true;
                for (const LiftedInstruction *inst = candidate.lpHead; inst && inst <= candidate.lpTail; ++inst)
                    if (inst->operation != LiftedOperation::NOP) {
                        empty = false;
                        break;
                    }
                if (!empty)
                    break;
                target = candidate.successors.front();
            }
            return target;
        };
        if (header.loopExit.has_value() && *header.loopExit < blocks.size()) {
            bool settle = (header.dwBlockFlags & static_cast<uint32_t>(LoopBlockFlags::RepeatUntilLoop)) != 0;
            if (!settle && (header.dwBlockFlags & static_cast<uint32_t>(LoopBlockFlags::WhileLoop)) != 0 && blocks[*header.loopExit].bType == BlockType::Standard) {
                const uint32_t candidate = settleExit(*header.loopExit);
                settle = candidate != *header.loopExit && candidate < blocks.size() && blocks[candidate].bType == BlockType::Standard &&
                         std::ranges::any_of(blocks[candidate].lpHead, blocks[candidate].lpTail + 1, [](const LiftedInstruction &instruction) {
                             return instruction.operation != LiftedOperation::NOP && instruction.operation != LiftedOperation::JUMP &&
                                    instruction.operation != LiftedOperation::PHI;
                         });
                if (settle) {
                    header.loopExit = candidate;
                    for (const uint32_t latch : latches)
                        blocks[latch].loopExit = candidate;
                }
            }
            if (settle && (header.dwBlockFlags & static_cast<uint32_t>(LoopBlockFlags::RepeatUntilLoop)) != 0) {
                const uint32_t settled = settleExit(*header.loopExit);
                if (settled != *header.loopExit) {
                    header.loopExit = settled;
                    for (const uint32_t latch : latches)
                        blocks[latch].loopExit = settled;
                }
            }
        }
        const bool whileOnly = (header.dwBlockFlags & static_cast<uint32_t>(LoopBlockFlags::WhileLoop)) != 0 &&
                               (header.dwBlockFlags & static_cast<uint32_t>(LoopBlockFlags::RepeatUntilLoop | LoopBlockFlags::ForNumericLoop |
                                   LoopBlockFlags::ForGeneralLoop | LoopBlockFlags::ForGeneralLoop_Pairs | LoopBlockFlags::ForGeneralLoop_Indexed)) == 0;
        const bool exitSharedByHeaderArm =
            header.loopExit.has_value() && *header.loopExit < blocks.size() &&
            std::ranges::any_of(
                header.successors, [&](uint32_t succ) { return succ != *header.loopExit && std::ranges::contains(blocks[*header.loopExit].predecessors, succ); }
            );
        const bool oldExitInside = header.loopExit.has_value() && *header.loopExit < blocks.size() && dominates(headerId, *header.loopExit) &&
                                   (reachesBefore(*header.loopExit, *header.loopLatch, headerId) || (!exitSharedByHeaderArm && inLoop(*header.loopExit)));
        const bool oldExitReturns = header.loopExit.has_value() && *header.loopExit < blocks.size() && blocks[*header.loopExit].bType == BlockType::Return;
        const bool oldExitLatch = header.loopExit.has_value() && *header.loopExit < blocks.size() && blocks[*header.loopExit].bType == BlockType::LoopLatch;
        if (header.loopExit.has_value() && *header.loopExit < blocks.size()) {
            if (!whileOnly || !((latches.size() > 1 && (oldExitInside || oldExitReturns)) || oldExitLatch))
                continue;
        } else if (whileOnly && latches.size() < 2)
            continue;
        if (++latchReachEpoch == 0) {
            std::ranges::fill(latchReachStamp, 0);
            latchReachEpoch = 1;
        }
        const auto reachesLatch = [&](uint32_t id) { return id < latchReachStamp.size() && latchReachStamp[id] == latchReachEpoch; };
        std::vector<uint32_t> reachPending;
        for (const uint32_t latch : latches) {
            if (latch >= blocks.size() || reachesLatch(latch))
                continue;
            latchReachStamp[latch] = latchReachEpoch;
            reachPending.push_back(latch);
        }
        while (!reachPending.empty()) {
            const uint32_t current = reachPending.back();
            reachPending.pop_back();
            if (current == headerId)
                continue;
            for (const uint32_t pred : blocks[current].predecessors) {
                if (pred >= blocks.size() || pred == headerId || reachesLatch(pred))
                    continue;
                latchReachStamp[pred] = latchReachEpoch;
                reachPending.push_back(pred);
            }
        }
        std::vector<uint32_t> exits;
        for (const uint32_t testId : conditionalTests) {
            if (testId == headerId || !inLoop(testId))
                continue;
            const auto &test = blocks[testId];
            bool reachesLatchArm = false;
            std::vector<uint32_t> testExits;
            for (const uint32_t successor : test.successors) {
                const bool armReaches = reachesLatch(successor);
                reachesLatchArm = reachesLatchArm || armReaches;
                if (!armReaches)
                    testExits.push_back(settleExit(successor));
            }
            if (!reachesLatchArm)
                continue;
            for (const uint32_t exit : testExits)
                if (std::ranges::find(exits, exit) == exits.end())
                    exits.push_back(exit);
        }
        if (exits.empty())
            continue;
        postDominatorTree();
        const auto postDominates = [&](uint32_t start, uint32_t candidate) {
            return start < blockCount && candidate < blockCount && postRank[start] != UINT32_MAX && postRank[candidate] != UINT32_MAX &&
                   postEnter[candidate] <= postEnter[start] && postLeave[start] <= postLeave[candidate];
        };
        uint32_t common = UINT32_MAX;
        for (const uint32_t exit : exits) {
            if (exit >= blockCount || postRank[exit] == UINT32_MAX)
                continue;
            if (common == UINT32_MAX)
                common = exit;
            else
                while (common != postExit && common < blocks.size() && !postDominates(exit, common))
                    common = postIdom[common];
            if (common == postExit)
                break;
        }
        if (common == UINT32_MAX || common == postExit || common >= blocks.size() || common == headerId)
            continue;
        if (oldExitLatch && !oldExitInside && !oldExitReturns && blocks[common].bType == BlockType::LoopHeader)
            continue;
        header.loopExit = common;
        for (const uint32_t latch : latches)
            blocks[latch].loopExit = common;
    }

    // Classify forward jumps inside loops against the loop exit.
    std::vector<const BasicBlock *> loopHeaders;
    for (const auto &block : blocks)
        if (block.bType == BlockType::LoopHeader && block.loopLatch)
            loopHeaders.push_back(&block);
    if (loopHeaders.empty())
        return;
    // nearest loop header among each block's dominators (itself included); -2 = not computed yet
    std::vector<int32_t> enclosingHeader(blocks.size(), -2);
    for (const auto *header : loopHeaders)
        if (header->dwBlockId < blocks.size())
            enclosingHeader[header->dwBlockId] = static_cast<int32_t>(header->dwBlockId);
    const auto parentOf = [&](int32_t id) {
        const auto it = domInfo.find(id);
        return it == domInfo.end() ? -1 : it->second.idom;
    };
    const auto headerAbove = [&](int32_t id) {
        std::vector<int32_t> chain;
        int32_t cursor = id;
        for (; cursor >= 0 && static_cast<size_t>(cursor) < blocks.size() && enclosingHeader[cursor] == -2; cursor = parentOf(cursor))
            chain.push_back(cursor);
        const int32_t found = cursor >= 0 && static_cast<size_t>(cursor) < blocks.size() ? enclosingHeader[cursor] : -1;
        for (const int32_t at : chain)
            enclosingHeader[at] = found;
        return found;
    };
    for (BasicBlock &blk : blocks) {
        if (blk.bType != BlockType::Standard)
            continue;
        if (blk.bTerminator != BlockTerminator::Unconditional)
            continue;
        if (!blk.lpTail || blk.lpTail->operation != LiftedOperation::JUMP)
            continue;

        int32_t jmpOffset = GetJumpOffset(blk.lpTail);
        if (jmpOffset == 0)
            continue; // a backward jump left Standard is a layout edge, classified like a forward one

        LiftedInstruction *targetInst = blk.lpTail + jmpOffset;
        int32_t targetId = -1;
        if (targetInst >= firstInstruction) {
            const size_t leaderIndex = static_cast<size_t>(targetInst - firstInstruction);
            if (leaderIndex < blockAtLeader.size())
                targetId = blockAtLeader[leaderIndex];
        }
        if (targetId < 0)
            for (const auto &b : blocks) {
                if (b.lpHead <= targetInst && targetInst <= b.lpTail) {
                    targetId = b.dwBlockId;
                    break;
                }
            }
        if (targetId < 0)
            continue;

        int32_t innermostHeader = -1;
        int32_t innermostExit = -1;
        int32_t innermostLatch = -1;
        // the deepest dominating loop header whose latch is not before this block
        for (int32_t header = headerAbove(static_cast<int32_t>(blk.dwBlockId)); header >= 0; header = headerAbove(parentOf(header))) {
            const auto &b = blocks[header];
            if (blk.lpHead->instructionIndex > blocks[*b.loopLatch].lpTail->instructionIndex)
                continue;
            innermostHeader = static_cast<int32_t>(b.dwBlockId);
            innermostExit = blocks[*b.loopLatch].loopExit.value_or(-1);
            innermostLatch = static_cast<int32_t>(*b.loopLatch);
            break;
        }

        if (innermostHeader < 0)
            continue; // not inside any loop

        // A jump over an else-arm to a merge inside the body is plain structure; only reaching the
        // latch (possibly through empty jump blocks) skips the rest of the iteration.
        const auto reachesLatchDirectly = [&](int32_t id) {
            for (int hops = 0; hops < 8 && id >= 0 && static_cast<size_t>(id) < blocks.size(); ++hops) {
                if (id == innermostLatch)
                    return true;
                const auto &b = blocks[id];
                if (b.successors.size() != 1 || !b.lpHead)
                    return false;
                for (const LiftedInstruction *inst = b.lpHead; inst <= b.lpTail; ++inst)
                    if (inst->operation != LiftedOperation::NOP && inst->operation != LiftedOperation::JUMP)
                        return false;
                id = static_cast<int32_t>(b.successors[0]);
            }
            return false;
        };

        // a value arm jumping over its sibling into an `until` test: both arms of one diamond meet in the latch
        const auto armOverSibling = [&] {
            const auto &latch = blocks[innermostLatch];
            if (targetId != innermostLatch || latch.bTerminator != BlockTerminator::Conditional)
                return false;
            const BasicBlock *arm = &blk;
            for (int hops = 0; hops < 8 && arm->predecessors.size() == 1; ++hops) {
                const auto &previous = blocks[arm->predecessors.front()];
                if (previous.bTerminator == BlockTerminator::Conditional || previous.successors.size() != 1)
                    break;
                arm = &previous;
            }
            if (arm->predecessors.size() != 1)
                return false;
            const auto &test = blocks[arm->predecessors.front()];
            if (test.bTerminator != BlockTerminator::Conditional || test.successors.size() != 2)
                return false;
            const uint32_t siblingId = test.successors.front() == arm->dwBlockId ? test.successors.back() : test.successors.front();
            const auto &sibling = blocks[siblingId];
            return sibling.predecessors.size() == 1 && sibling.successors.size() == 1 && sibling.successors.front() == static_cast<uint32_t>(targetId) &&
                   sibling.lpTail + 1 == latch.lpHead && blk.lpTail < sibling.lpHead;
        };

        if (innermostExit >= 0 && targetId == innermostExit) {
            blk.bType = BlockType::Break;
            Explain(blk, "structure: forward JUMP targets innermost loop exit B{}; classify break", targetId);
        } else if (dominates(innermostHeader, targetId) && reachesLatchDirectly(targetId) && !armOverSibling()) {
            blk.bType = BlockType::Continue;
            Explain(blk, "structure: forward JUMP reaches loop latch B{} of header B{}; classify continue", innermostLatch, innermostHeader);
        }
    }

    // Classify forward jumps inside loops.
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
    if (!force) {
        const auto dominators = ImmediateDominators(func);
        const DominatorIntervals intervals(dominators);
        const auto dominates = [&](int32_t ancestor, int32_t block) { return intervals.Dominates(ancestor, block); };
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
    // a glue jump several chains share says nothing about where any one of them goes; a JUMPBACK is a loop's latch, not glue
    const auto jumpBack = [&](int32_t at) {
        const auto &operands = instructions[at].operands;
        return operands.size() > 1 && operands[1].type == LiftedOperandType::ImmediateBool && operands[1].value.imm.b;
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
    permute(lifted->recoveredCallAt);
    for (auto &close : lifted->upvalueCloses)
        if (close.first >= 0 && close.first < size)
            close.first = moved[close.first];
    // readers take the first close past a capture as the one ending its cell
    std::ranges::sort(lifted->upvalueCloses);

    auto *deserialized = lifted->lpDeserialized;
    ReencodeLines(*deserialized, origin, size);
    deserialized->locvars.clear();

    Explain(func.basicBlocks.front(), "layout: shuffled blocks laid out again in compiler order");
    instructions = std::move(rebuilt);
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
static bool DropJumpTrampolines(LiftedFunction &lifted) {
    auto &instructions = lifted.instructions;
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
    bool changed = false;
    for (int32_t at = 0; at + 2 < size; ++at) {
        auto &skip = instructions[at], &far = instructions[at + 1], &op = instructions[at + 2];
        if (skip.operation != LiftedOperation::JUMP || far.operation != LiftedOperation::JUMP || targetOf(at) != at + 2 || targetOf(at + 2) != at + 1)
            continue;
        const auto target = targetOf(at + 1);
        if (!target)
            continue;
        const auto operand = *ControlFlowAnalyzer::JumpOperand(op.operation);
        op.operands[operand.first].value.imm.n = *target - (at + 2) - operand.second - biasOf(op.operation);
        for (auto *trampoline : {&skip, &far}) {
            trampoline->operation = LiftedOperation::NOP;
            trampoline->operands.clear();
        }
        changed = true;
    }
    return changed;
}

// A test that cannot run a metamethod, choosing between two copies of the same straight-line code that
// meet again, decides nothing: run the fallthrough copy.
static bool FoldTwinArms(LiftedFunction &lifted) {
    auto &instructions = lifted.instructions;
    const auto size = static_cast<int32_t>(instructions.size());
    // `skip` names an operand left out, a test's offset
    const auto same = [](const LiftedInstruction &a, const LiftedInstruction &b, size_t skip = SIZE_MAX) {
        if (a.operation != b.operation || a.operands.size() != b.operands.size())
            return false;
        for (size_t i = 0; i < a.operands.size(); ++i)
            if (i != skip && (a.operands[i].type != b.operands[i].type ||
                (a.operands[i].type == LiftedOperandType::Register ? a.operands[i].value.reg != b.operands[i].value.reg
                                                                   : a.operands[i].value.imm.u != b.operands[i].value.imm.u)))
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
    bool changed = false;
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
                LiftedOperand offset = branch.operands[ControlFlowAnalyzer::JumpOperand(branch.operation)->first];
                offset.value.imm.n = offsetOf(branch);
                branch.operation = LiftedOperation::JUMP;
                branch.operands = {offset};
                changed = true;
            }
            continue;
        }
        const auto twin = settle(at + offsetOf(branch));
        branch.operation = LiftedOperation::NOP;
        branch.operands.clear();
        changed = true;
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
                hash = hash * 31 + (instruction.operands[i].type == LiftedOperandType::Register ? instruction.operands[i].value.reg : instruction.operands[i].value.imm.u);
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
    // too; retargeting one twin onto the other leaves this unchanged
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
            retarget(dropped, kept, std::nullopt);
            gone.insert(dropped);
            changed = true;
            break;
        }
    }
    return changed;
}

// a register tested for equality against three or more distinct constants may be a flattened dispatcher's state
static bool HasDispatchCandidate(const LiftedFunction &lifted) {
    boost::unordered_flat_map<uint8_t, boost::unordered_flat_set<uint64_t>> comparands;
    for (const auto &instruction : lifted.instructions) {
        const auto &ops = instruction.operands;
        if (instruction.operation != LiftedOperation::JUMPXEQK || ops.size() < 3 || ops[0].type != LiftedOperandType::Register)
            continue;
        auto &seen = comparands[ops[0].value.reg];
        seen.insert((static_cast<uint64_t>(ops[2].type) << 56) ^ ops[2].value.imm.u);
        if (seen.size() >= 3)
            return true;
    }
    return false;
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
static bool DispatchRemains(const AnalyzedFunction &func, const std::bitset<256> &states) {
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
        // a state is a number, so a test against another constant is the program's own; a dispatch tests equality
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

void ControlFlowAnalyzer::DetermineBasicBlocksInternalAdvanced(AnalyzedFunction &func) {
    SetDebugFunction(func.lpLiftedFunction);
    if (const bool trampolines = DropJumpTrampolines(*func.lpLiftedFunction); DropNopSkips(*func.lpLiftedFunction) || trampolines)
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
                FoldTwinArms(*func.lpLiftedFunction);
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
                for (auto &block : func.basicBlocks)
                    if (!live[block.dwBlockId] && block.lpHead)
                        for (auto *inst = block.lpHead; inst <= block.lpTail; ++inst)
                            if (inst->operation != LiftedOperation::NOP) {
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
                if (FoldTwinArms(*func.lpLiftedFunction)) {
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
    if (m_threadingUndone.contains(lifted) || !HasDispatchCandidate(*lifted)) {
        passes();
    } else {
        auto *deserialized = lifted->lpDeserialized;
        auto instructions = lifted->instructions;
        auto inlineOrigin = lifted->inlineOrigin;
        auto recoveredCallAt = lifted->recoveredCallAt;
        auto upvalueCloses = lifted->upvalueCloses;
        auto lineinfo = deserialized->lineinfo;
        auto locvars = deserialized->locvars;
        const auto abslineinfoOffset = deserialized->abslineinfoOffset;
        const auto linegaplog2 = deserialized->linegaplog2;
        m_threadingAllowed = true;
        passes();
        // a loop latch the states share merges what each one stored; laid out again, every store has a jump of its own
        bool relaid = false;
        const auto pending = [&] {
            const auto states = m_dispatchStates.find(lifted);
            return states == m_dispatchStates.end() || DispatchRemains(func, states->second);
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
        if (states == m_dispatchStates.end() ? relaid : DispatchRemains(func, states->second) || CrossesJoin(func) || LatchHeadsLoop(func)) {
            m_threadingUndone.insert(lifted);
            if (states != m_dispatchStates.end())
                m_dispatchStates.erase(states);
            Explain(func.basicBlocks.front(), "optimize: threading left part of the dispatcher live; undone");
            lifted->instructions = std::move(instructions);
            lifted->inlineOrigin = std::move(inlineOrigin);
            lifted->recoveredCallAt = std::move(recoveredCallAt);
            lifted->upvalueCloses = std::move(upvalueCloses);
            deserialized->lineinfo = std::move(lineinfo);
            deserialized->locvars = std::move(locvars);
            deserialized->abslineinfoOffset = abslineinfoOffset;
            deserialized->linegaplog2 = linegaplog2;
            func.basicBlocks = this->PartitionBlocks(lifted);
            this->LinkBasicBlocks(func.basicBlocks);
            passes();
        }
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

    for (const auto &[shape, members] : copies) {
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

        auto *const instructions = func.lpLiftedFunction->instructions.data();
        const auto target = blocks[kept].lpTail - instructions;
        for (const uint32_t id : members) {
            if (id == kept)
                continue;
            auto *copy = blocks[id].lpTail;
            copy->operation = LiftedOperation::JUMP;
            copy->operands.assign(1, LiftedOperand{});
            copy->operands[0].type = LiftedOperandType::ImmediateInteger;
            copy->operands[0].value.imm.n = static_cast<int32_t>(target - (copy - instructions));
            copy->instructionRemarks = std::format("INFO: copied return converges on PC {}", target);
        }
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
            const auto &join = blocks[fallthrough.successors[0]];
            if (join.lpHead != taken.lpTail + 1 || join.predecessors.size() != 2)
                continue;
        } else if (!ConstantSelect(func, header, falseLoad, falseJump, trueLoad)) {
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

// The VM nils every frame slot above the parameters on entry, so a register can be known before any write.
// Optimistic propagation over executable edges only: a branch decided by constants never feeds its dead arm.
struct FoldTableShape;
// a register's value as constant folding knows it; a table is one no other register or call can reach
struct FoldValue {
    // Falsy, Truthy and Range (numbers in [number, upper]) are what a join of differing values still knows; only tests read them
    enum class Kind : uint8_t { Nil, Bool, Number, String, Table, Falsy, Truthy, Range } kind;
    bool boolean = false;
    double number = 0;
    const std::string *text = nullptr;
    // owned by the fold that made it, which outlives every value it hands out
    const FoldTableShape *table = nullptr;
    double upper = 0;
    enum class Special : uint8_t { None, NaN, PosInf, NegInf } special = Special::None;
    bool Truthy() const { return kind != Kind::Nil && kind != Kind::Falsy && (kind != Kind::Bool || boolean); }
    bool Lossy() const { return kind == Kind::Falsy || kind == Kind::Truthy || kind == Kind::Range; }
    bool IsNaN() const { return kind == Kind::Number && (special == Special::NaN || Fission::IsNaNDouble(number)); }
    bool IsFinite() const { return kind != Kind::Number || (special == Special::None && Fission::IsFiniteDouble(number)); }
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
    case Kind::Table:
        return table == other.table || (table && other.table && table->array == other.table->array && table->fields == other.table->fields);
    }
    return false;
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

static std::optional<FoldValue> FoldArithmetic(LiftedOperation operation, const FoldValue &lhs, const FoldValue &rhs) {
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
        if (rhsNaN || rhs.number == 0)
            return MakeNumber(1.0);
        if (lhsNaN)
            return MakeNaN();
        if (!lhsInf && lhs.number == 1.0)
            return MakeNumber(1.0);
        if (!rhsInf && rhs.number == 0.0)
            return MakeNumber(1.0);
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
                if (reciprocal)
                    return MakeNumber(0.0);
                const bool odd = std::floor(rhs.number) == rhs.number && std::fmod(rhs.number, 2.0) != 0.0;
                return MakeInfinity(odd && IsNegative(lhs));
            }
            return MakeNaN();
        }
        return MakeNumber(std::pow(lhs.number, rhs.number));
    }
    default:
        return std::nullopt;
    }
}

static FoldValue FoldNegate(const FoldValue &value) {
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
    const auto *proto = deserialized->subfunctions[k];
    const auto found = std::ranges::find(parent.subfunctions, proto, &LiftedFunction::lpDeserialized);
    return found == parent.subfunctions.end() ? nullptr : &*found;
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
            mix(operand.type == LiftedOperandType::Register ? operand.value.reg : operand.value.imm.u);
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
        case LiftedOperation::ADD:
        case LiftedOperation::SUB:
        case LiftedOperation::MUL:
        case LiftedOperation::ADDK:
        case LiftedOperation::SUBK:
        case LiftedOperation::MULK:
            return true;
        default:
            return isBranch(instruction.operation);
        }
    };
    for (const auto &instruction : func.lpLiftedFunction->instructions)
        if (!predicateOp(instruction))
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
                if ((used & ~scratch).none() && predicateOp(*instruction))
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
                    if ((used & ~registers).none() && predicateOp(*instruction))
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
        const auto numberSpan = [](const Value &value) -> std::optional<std::pair<double, double>> {
            if (value.kind == Value::Kind::Number && value.IsFinite())
                return std::pair{value.number, value.number};
            if (value.kind == Value::Kind::Range)
                return std::pair{value.number, value.upper};
            return std::nullopt;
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
                const auto x = numberSpan(*lhs), y = numberSpan(*rhs);
                if (!x || !y)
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
                return std::nullopt;
            }
        };
        const auto joinFixed = [](const Value &a, const Value &b) -> std::optional<Value> {
            if (a.kind == Value::Kind::Table || b.kind == Value::Kind::Table) {
                if (a.kind == Value::Kind::Table && b.kind == Value::Kind::Table && a.table == b.table)
                    return a;
                return std::nullopt;
            }
            if (a == b)
                return a;
            const auto span = [](const Value &value) -> std::optional<std::pair<double, double>> {
                if (value.kind == Value::Kind::Number)
                    return std::pair{value.number, value.number};
                if (value.kind == Value::Kind::Range)
                    return std::pair{value.number, value.upper};
                return std::nullopt;
            };
            const auto x = span(a), y = span(b);
            if (x && y) {
                const double low = (std::min)(x->first, y->first), high = (std::max)(x->second, y->second);
                if (!Fission::IsFiniteDouble(low) || !Fission::IsFiniteDouble(high))
                    return std::nullopt;
                return Value{Value::Kind::Range, false, low, nullptr, nullptr, high};
            }
            if (!a.Truthy() && !b.Truthy())
                return Value{Value::Kind::Falsy};
            if (a.Truthy() && b.Truthy())
                return Value{Value::Kind::Truthy};
            return std::nullopt;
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
                    else if (auto next = joinFixed(*joined, *value))
                        joined = std::move(*next);
                    else {
                        known = false;
                        break;
                    }
                }
                if (!known)
                    joined.reset();
                if (joined != fixed[reg]) {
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
    {
        const auto dominators = ImmediateDominators(func);
        const DominatorIntervals intervals(dominators);
        const auto dominates = [&](int32_t ancestor, int32_t block) { return intervals.Dominates(ancestor, block); };
        irreducible = Irreducible(blocks, dominates);
        if (!irreducible && stateRegisters.none() && std::ranges::none_of(blocks, testsCandidates) && std::ranges::none_of(blocks, testsArithmetic))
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
    const auto join = [](const Value &a, const Value &b) -> std::optional<Value> {
        if (a == b)
            return a;
        if (!a.Truthy() && !b.Truthy())
            return Value{Value::Kind::Falsy};
        if (!a.Truthy() || !b.Truthy())
            return std::nullopt;
        const auto span = [](const Value &v) -> std::optional<std::pair<double, double>> {
            if (v.kind == Value::Kind::Number && !v.IsNaN())
                return std::pair{v.number, v.number};
            if (v.kind == Value::Kind::Range)
                return std::pair{v.number, v.upper};
            return std::nullopt;
        };
        const auto x = span(a), y = span(b);
        if (!x || !y)
            return Value{Value::Kind::Truthy};
        Value range{Value::Kind::Range, false, std::min(x->first, y->first)};
        range.upper = std::max(x->second, y->second);
        return range;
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
                     !(value.number == 0 && std::signbit(value.number)))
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
    const auto step = [&](const LiftedInstruction &instruction, State &state) {
        const auto *inst = &instruction;
        const auto &ops = inst->operands;
        const auto operation = inst->operation;
        // a fresh table read anywhere but as the subject of its own length, index or store can be reached from elsewhere
        for (size_t index = 0; index < ops.size(); ++index) {
            if (!tableOf(state, ops[index]))
                continue;
            const bool subject = (index == 1 && (operation == LiftedOperation::LENGTH || operation == LiftedOperation::GETTABLEN || operation == LiftedOperation::GETTABLE ||
                                                 operation == LiftedOperation::GETTABLEKS || operation == LiftedOperation::SETTABLEN ||
                                                 operation == LiftedOperation::SETTABLEKS)) ||
                                 (index == 0 && operation == LiftedOperation::SETLIST) ||
                                 (operation == LiftedOperation::MOVE && ops.size() >= 2 && ops[0].value.reg == ops[1].value.reg);
            if (!subject)
                state.erase(ops[index].value.reg);
        }
        const auto reshape = [&](uint8_t reg, auto &&edit) {
            auto *shape = newShape(*state[reg].table);
            if (edit(*shape))
                state[reg].table = shape;
            else
                state.erase(reg);
        };
        switch (operation) {
        case LiftedOperation::SETLIST:
            if (ops.size() >= 4) {
                const auto count = ops[2].value.imm.n - 1;
                // a table stored as an element is reachable through the list from now on
                for (int32_t offset = 0; offset < count && ops[1].value.reg + offset <= 0xFF; ++offset)
                    if (const auto source = state.find(static_cast<uint8_t>(ops[1].value.reg + offset));
                        source != state.end() && source->second.kind == Value::Kind::Table && source->first != ops[0].value.reg)
                        state.erase(source);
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
                state.erase(ops[1].value.reg);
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
            result = Value{Value::Kind::Table, false, 0, nullptr, newShape()};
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
            result = Value{Value::Kind::Table, false, 0, nullptr, shape};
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
        case LiftedOperation::NEWCLOSURE:
        case LiftedOperation::DUPCLOSURE:
            break;
        case LiftedOperation::CONCAT:
            if (auto text = concatenation(instruction, state))
                result = Value{Value::Kind::String, false, 0, &concatenated.emplace_back(std::move(*text))};
            break;
        case LiftedOperation::AND:
        case LiftedOperation::OR:
        case LiftedOperation::ANDK:
        case LiftedOperation::ORK:
            if (const auto lhs = ops.size() >= 3 ? read(state, ops[1]) : std::nullopt) {
                const bool keep = lhs->Truthy() == (operation == LiftedOperation::OR || operation == LiftedOperation::ORK);
                result = keep ? lhs : read(state, ops[2]);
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
                                                                call->operation == LiftedOperation::GETUPVAL) &&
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
            if (inst == block.lpTail && isBranch(inst->operation))
                break;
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
            if (lhs && rhs && lhs->kind == Value::Kind::Range && rhs->kind == Value::Kind::Number && !rhs->IsNaN() &&
                (rhs->number < lhs->number || rhs->number > lhs->upper))
                return ops[3].value.imm.b;
            return lhs && rhs && !lhs->Lossy() ? std::optional{(*lhs == *rhs) != ops[3].value.imm.b} : std::nullopt;
        }
        if (ops.size() < 3)
            return std::nullopt;
        const auto lhs = loose(state, ops[0]), rhs = loose(state, ops[2]);
        if (!lhs || !rhs)
            return std::nullopt;
        if (lhs->Lossy() || rhs->Lossy()) {
            const auto span = [](const Value &v) -> std::optional<std::pair<double, double>> {
                if (v.kind == Value::Kind::Number && !v.IsNaN())
                    return std::pair{v.number, v.number};
                if (v.kind == Value::Kind::Range)
                    return std::pair{v.number, v.upper};
                return std::nullopt;
            };
            const auto x = span(*lhs), y = span(*rhs);
            if (!x || !y)
                return std::nullopt;
            switch (branch->operation) {
            case LiftedOperation::JUMPIFEQ:
            case LiftedOperation::JUMPIFNOTEQ:
                if (x->second < y->first || y->second < x->first)
                    return branch->operation == LiftedOperation::JUMPIFNOTEQ;
                return std::nullopt;
            case LiftedOperation::JUMPIFLT:
            case LiftedOperation::JUMPIFNOTLT:
                if (x->second < y->first || x->first >= y->second)
                    return (x->second < y->first) == (branch->operation == LiftedOperation::JUMPIFLT);
                return std::nullopt;
            case LiftedOperation::JUMPIFLE:
            case LiftedOperation::JUMPIFNOTLE:
                if (x->second <= y->first || x->first > y->second)
                    return (x->second <= y->first) == (branch->operation == LiftedOperation::JUMPIFLE);
                return std::nullopt;
            default:
                return std::nullopt;
            }
        }
        if (branch->operation == LiftedOperation::JUMPIFEQ || branch->operation == LiftedOperation::JUMPIFNOTEQ) {
            // a known table was never copied or passed on, so two registers hold two tables, neither with a metatable
            if (lhs->kind == Value::Kind::Table && rhs->kind == Value::Kind::Table)
                return std::optional{(ops[0].value.reg == ops[2].value.reg) == (branch->operation == LiftedOperation::JUMPIFEQ)};
            return (*lhs == *rhs) == (branch->operation == LiftedOperation::JUMPIFEQ);
        }
        // Luau compares strings bytewise, as std::string::compare does
        if (strings && lhs->kind == Value::Kind::String && rhs->kind == Value::Kind::String) {
            const int order = lhs->text->compare(*rhs->text);
            if (branch->operation == LiftedOperation::JUMPIFLT || branch->operation == LiftedOperation::JUMPIFNOTLT)
                return (order < 0) == (branch->operation == LiftedOperation::JUMPIFLT);
            return (order <= 0) == (branch->operation == LiftedOperation::JUMPIFLE);
        }
        if (lhs->kind != Value::Kind::Number || rhs->kind != Value::Kind::Number)
            return std::nullopt;
        const bool unordered = lhs->IsNaN() || rhs->IsNaN();
        if (branch->operation == LiftedOperation::JUMPIFLT || branch->operation == LiftedOperation::JUMPIFNOTLT)
            return (!unordered && lhs->number < rhs->number) == (branch->operation == LiftedOperation::JUMPIFLT);
        return (!unordered && lhs->number <= rhs->number) == (branch->operation == LiftedOperation::JUMPIFLE);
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
        // a way into the middle of the loop would leave it unsummarized
        auto [entry, fresh] = singleEntry.try_emplace(header, true);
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
                return succ < blocks.size() && (blocks[succ].lpHead == last + 1) == *fallthrough;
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
        const auto merge = [&](uint32_t id, uint32_t succ, const State &edge) {
            auto &target = in[succ];
            bool changed = false;
            bool joinedAny = false;
            if (!target) {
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
                    if (it->second == entry.second)
                        return false;
                    // a dispatcher's state keeps exact values only: threading reads a known state as the one it carries
                    auto joined = stateRegisters.test(entry.first) ? std::nullopt : join(entry.second, it->second);
                    if (joined && !(*joined == entry.second)) {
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
            const State out = transfer(block, *in[id]);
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
                if (decision && (blocks[succ].lpHead == takenHead) != *decision)
                    continue;
                State withFact;
                if (fact && blocks[succ].lpHead == fact->head) {
                    withFact = out;
                    withFact[fact->reg] = fact->value;
                }
                const State &edge = fact && blocks[succ].lpHead == fact->head ? withFact : out;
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
                merge(id, succ, edge);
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
                const auto next = use[id] | (out & ~def[id]);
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
                return succ < blocks.size() && (blocks[succ].lpHead == takenHead) == decision;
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
            };
            std::vector<Stop> path;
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
                            at = arrival;
                            path.push_back({at, written});
                            steps += missed - 1;
                            continue;
                        }
                    }
                }
                const auto &block = blocks[at];
                if (!block.lpHead)
                    break;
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
                        return succ < blocks.size() && (blocks[succ].lpHead == takenHead) == *decision;
                    });
                    if (it == block.successors.end())
                        break;
                    next = *it;
                    if (stateTest) {
                        ++decided;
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
                at = next;
                if (decided)
                    path.push_back({at, written});
                if (at == entry)
                    break;
            }
            if (steps == blocks.size())
                continue;
            // the walk can run on through a state body made of constant stores; stop where everything skipped is dead
            while (!path.empty()) {
                if (!entersMidLoop(from.dwBlockId, path.back().block, matched)) {
                    if (path.back().written.none())
                        break;
                    if (liveIn.empty())
                        computeLiveness(nullptr);
                    if ((path.back().written & liveIn[path.back().block]).none())
                        break;
                }
                path.pop_back();
            }
            if (path.empty() || path.back().block == entry)
                continue;
            at = path.back().block;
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
                bool clean = true;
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
                        return succ < blocks.size() && (blocks[succ].lpHead == takenHead) == *decision;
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
    // the edges the dataflow found live, for the dead state stores below
    std::vector<std::vector<uint32_t>> effective(m_dispatchStates.contains(func.lpLiftedFunction) && stateRegisters.any() && !threaded ? blocks.size() : 0);
    bool stateFolded = false;
    for (size_t id = 0; id < blocks.size(); ++id) {
        auto &block = blocks[id];
        // a block the dataflow never enters still settles a test on its own constants; left standing, it reads as a live
        // latch of a loop its header always leaves
        if (!in[id] && !testsConstants(block) && !testsFixed(block))
            continue;
        const bool stateTest = in[id] && m_dispatchStates.contains(func.lpLiftedFunction) && testsAmong(block, stateRegisters);
        const bool gated = irreducible || testsScratch(block) || (in[id] && testsAmong(block, liveScratch)) || stateTest || testsConstants(block) || testsFixed(block);
        if (!gated && effective.empty())
            continue;
        // the compiler never folds a string comparison, so outside a threaded dispatcher's junk one is the source's own test
        const auto decision = decide(block, transfer(block, in[id] ? *in[id] : State{}), m_dispatchStates.contains(func.lpLiftedFunction));
        if (!effective.empty() && in[id]) {
            const LiftedInstruction *takenHead = decision ? block.lpTail + GetJumpOffset(block.lpTail) : nullptr;
            for (const uint32_t succ : block.successors)
                if (succ < blocks.size() && in[succ] && (!decision || (blocks[succ].lpHead == takenHead) == *decision))
                    effective[id].push_back(succ);
        }
        if (!gated || !decision)
            continue;
        stateFolded |= stateTest;
        auto *branch = block.lpTail;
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
                    !live.test(inst->operands[0].value.reg)) {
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

    // with every test of the scratch registers gone, what computed them is dead
    if (changed && scratch.any() &&
        (std::ranges::none_of(blocks, [&](const BasicBlock &block) { return in[block.dwBlockId] && testsScratch(block); }))) {
        // a block the constants rule out may still be laid out: what it reads before writing keeps its producers
        std::bitset<256> kept;
        for (const auto &block : blocks) {
            if (in[block.dwBlockId] || !block.lpHead)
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
                for (auto *cursor = block.lpHead; cursor <= block.lpTail; ++cursor)
                    reached.push_back(cursor);
                if (isBranch(block.lpTail->operation))
                    kept |= readsOf(*block.lpTail) & scratch;
            }
        for (bool grew = true; grew;) {
            grew = false;
            for (const auto *cursor : reached)
                if (cursor->operation != LiftedOperation::NOP && definesFirst(*cursor) && kept.test(cursor->operands[0].value.reg)) {
                    const auto sources = readsOf(*cursor) & scratch & ~kept;
                    grew |= sources.any();
                    kept |= sources;
                }
        }
        for (auto *cursor : reached) {
            auto &instruction = *cursor;
            switch (instruction.operation) {
            case LiftedOperation::LOAD:
            case LiftedOperation::MOVE:
            case LiftedOperation::NOT:
            case LiftedOperation::ADD:
            case LiftedOperation::SUB:
            case LiftedOperation::MUL:
            case LiftedOperation::ADDK:
            case LiftedOperation::SUBK:
            case LiftedOperation::MULK:
                break;
            default:
                continue;
            }
            if (!instruction.operands.empty() && instruction.operands[0].type == LiftedOperandType::Register && scratch.test(instruction.operands[0].value.reg) &&
                !kept.test(instruction.operands[0].value.reg) && std::ranges::all_of(instruction.operands, [&](const LiftedOperand &operand) {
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
        junk &= ~cells;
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
                    case LiftedOperation::ADD:
                    case LiftedOperation::SUB:
                    case LiftedOperation::MUL:
                    case LiftedOperation::ADDK:
                    case LiftedOperation::SUBK:
                    case LiftedOperation::MULK:
                        safe = std::all_of(ops.begin() + 1, ops.end(), [&](const LiftedOperand &operand) {
                            const auto value = read(state, operand);
                            return value && value->kind == Value::Kind::Number;
                        });
                        break;
                    default:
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
    m_flattened = m_flattened || !splits.empty();
    if (!changed && !splits.empty() && SplitStateBodies(func, splits)) {
        threaded = true;
        return true;
    }
    return changed;
}

// a latch operand names the word before the body, as NormalizeLayout reads it
static int32_t LatchBias(LiftedOperation operation) { return operation == LiftedOperation::FORNLOOP || operation == LiftedOperation::FORGLOOP ? 1 : 0; }

static int32_t JumpTargetOf(const LiftedInstruction &instruction, int32_t at) {
    const auto jump = ControlFlowAnalyzer::JumpOperand(instruction.operation);
    return at + instruction.operands[jump->first].value.imm.n + jump->second + LatchBias(instruction.operation);
}

static void PointJumpAt(LiftedInstruction &instruction, int32_t at, int32_t target) {
    const auto jump = *ControlFlowAnalyzer::JumpOperand(instruction.operation);
    instruction.operands[jump.first].value.imm.n = target - at - jump.second - LatchBias(instruction.operation);
}

// Copies of blocks appended past the end of a function's stream, with the stream position each one copies.
struct AppendedCopies {
    std::vector<LiftedInstruction> instructions;
    std::vector<int32_t> origin;
};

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
                    if (static_cast<int32_t>(succ) == head)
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
    for (const auto &[jumpAt, copy] : redirects)
        PointJumpAt(instructions[jumpAt], jumpAt, copy);
    CommitRegionCopies(*lifted, size, copies);
    return true;
}

// Luau has no goto, so a loop entered at two blocks has no structured form. Every entry but one gets its own copy of
// what it runs before reaching the kept entry, leaving the loop entered only there.
static bool SameOperand(const LiftedOperand &a, const LiftedOperand &b) {
    if (a.type != b.type)
        return false;
    switch (a.type) {
    case LiftedOperandType::Register:
        return a.value.reg == b.value.reg;
    case LiftedOperandType::ImmediateNil:
        return true;
    case LiftedOperandType::ImmediateBool:
        return a.value.imm.b == b.value.imm.b;
    default:
        return a.value.imm.u == b.value.imm.u;
    }
}

// the same instruction, apart from the operand that says where it jumps; `inverted` compares a test against its negation
static bool SameInstruction(const LiftedInstruction &a, const LiftedInstruction &b, bool inverted = false) {
    const auto negation = [](LiftedOperation operation) -> std::optional<LiftedOperation> {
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
    if (inverted ? negation(a.operation) != b.operation : a.operation != b.operation)
        return false;
    if (a.operands.size() != b.operands.size())
        return false;
    const auto jump = ControlFlowAnalyzer::JumpOperand(a.operation);
    for (size_t index = 0; index < a.operands.size(); ++index) {
        if (jump && index == jump->first)
            continue;
        // JUMPXEQK negates through its NOT flag
        if (inverted && a.operation == LiftedOperation::JUMPXEQK && index == 3) {
            if (a.operands[3].type != LiftedOperandType::ImmediateBool || b.operands[3].type != LiftedOperandType::ImmediateBool ||
                a.operands[3].value.imm.b == b.operands[3].value.imm.b)
                return false;
            continue;
        }
        if (!SameOperand(a.operands[index], b.operands[index]))
            return false;
    }
    return true;
}

// Whether running from `a` and from `b` executes the same instructions down equivalent paths, however the code is laid
// out: NOPs and plain jumps are skipped, and a test may be negated with its arms swapped.
static bool RunsAlike(const std::vector<LiftedInstruction> &code, int32_t a, int32_t b) {
    const auto size = static_cast<int32_t>(code.size());
    boost::unordered_flat_set<std::pair<int32_t, int32_t>> assumed;
    std::vector<std::pair<int32_t, int32_t>> pending{{a, b}};
    size_t budget = 1 << 14;
    const auto settle = [&](int32_t pc) {
        for (size_t hops = 0; pc >= 0 && pc < size && hops < 256; ++hops) {
            if (code[pc].operation == LiftedOperation::NOP)
                ++pc;
            else if (code[pc].operation == LiftedOperation::JUMP && !code[pc].operands.empty())
                pc = JumpTargetOf(code[pc], pc);
            else
                return pc;
        }
        return -1;
    };
    while (!pending.empty()) {
        auto [x, y] = pending.back();
        pending.pop_back();
        while (true) {
            if (--budget == 0)
                return false;
            x = settle(x);
            y = settle(y);
            if (x < 0 || y < 0)
                return false;
            if (x == y || !assumed.emplace(x, y).second)
                break;
            const auto &p = code[x], &q = code[y];
            const auto jump = ControlFlowAnalyzer::JumpOperand(p.operation);
            if (p.operation == LiftedOperation::RETURN) {
                if (!SameInstruction(p, q))
                    return false;
                break;
            }
            if (!jump || p.operation == LiftedOperation::FASTCALL || p.operation == LiftedOperation::FASTCALL1 || p.operation == LiftedOperation::FASTCALL2 ||
                p.operation == LiftedOperation::FASTCALL2K || p.operation == LiftedOperation::FASTCALL3) {
                if (!SameInstruction(p, q))
                    return false;
                ++x;
                ++y;
                continue;
            }
            // p is a jump; a non-jump q cannot match it, and dereferencing an empty jump operand below would abort.
            if (!ControlFlowAnalyzer::JumpOperand(q.operation))
                return false;
            if (p.operation == LiftedOperation::LOADNJUMP) {
                if (!SameInstruction(p, q))
                    return false;
                x = JumpTargetOf(p, x);
                y = JumpTargetOf(q, y);
                continue;
            }
            const int32_t takenX = JumpTargetOf(p, x), takenY = JumpTargetOf(q, y);
            if (SameInstruction(p, q)) {
                pending.emplace_back(takenX, takenY);
                pending.emplace_back(x + 1, y + 1);
            } else if (SameInstruction(p, q, true)) {
                pending.emplace_back(takenX, y + 1);
                pending.emplace_back(x + 1, takenY);
            } else
                return false;
            break;
        }
    }
    return true;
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
    if (!truthy || walk == &header)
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
            PointJumpAt(code[at], at, stub);
        }
    }
    if (copies.instructions.empty())
        return false;
    CommitRegionCopies(*lifted, size, copies);
    return true;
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
        PointJumpAt(*from.lpTail, pcOf(from.lpTail), landing->landing);
        changed = true;
    }
    return changed;
}

// A conditional branch often materialises its condition into a boolean register that a later block tests:
// `test -> arm sets flag true/false -> test flag`. Thread known flag values through those test blocks so
// the surrounding loops and branches see the original condition directly.
static bool ThreadConstantFlagTests(AnalyzedFunction &func) {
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
        case LiftedOperation::ADD:
        case LiftedOperation::SUB:
        case LiftedOperation::MUL:
        case LiftedOperation::ADDK:
        case LiftedOperation::SUBK:
        case LiftedOperation::MULK:
        case LiftedOperation::LENGTH:
            return !instruction.operands.empty() && instruction.operands[0].type == LiftedOperandType::Register &&
                   registerReads[instruction.operands[0].value.reg] == 0;
        default:
            return false;
        }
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
        if (!pure || test.predecessors.empty())
            continue;
        const uint8_t reg = branch->operands[0].value.reg;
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
        bool redirected = false;
        for (const uint32_t predId : test.predecessors) {
            if (predId >= blocks.size())
                continue;
            const auto &pred = blocks[predId];
            if (!pred.lpTail || pred.lpTail->operation != LiftedOperation::JUMP)
                continue;
            const int32_t predPc = pcOf(pred.lpTail);
            if (predPc < 0 || JumpTargetOf(*pred.lpTail, predPc) != static_cast<int32_t>(testHeadPc))
                continue;
            const auto value = valueAtPred(predId, reg);
            if (!value)
                continue;
            const uint32_t destination = *value ? trueBlock : falseBlock;
            if (destination == test.dwBlockId || destination >= blocks.size() || !blocks[destination].lpHead)
                continue;
            PointJumpAt(*pred.lpTail, predPc, pcOf(blocks[destination].lpHead));
            redirected = true;
        }
        if (redirected)
            return true;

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
        branch->operation = LiftedOperation::JUMP;
        branch->operands.assign(1, LiftedOperand{LiftedOperandType::ImmediateInteger, {}});
        PointJumpAt(*branch, branchPc, pcOf(blocks[destination].lpHead));
        return true;
    }
    return false;
}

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
    func.basicBlocks = PartitionBlocks(lifted);
    LinkBasicBlocks(func.basicBlocks);
    // laid out with a jump into every join, each way into an entry is a jump the dispatch can point at its stub
    if (NormalizeLayout(func, true)) {
        func.basicBlocks = PartitionBlocks(lifted);
        LinkBasicBlocks(func.basicBlocks);
    }
    bool split = false;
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
            if (head.operation == LiftedOperation::JUMP || head.operation == LiftedOperation::NOP)
                continue;
            for (const auto &block : blocks) {
                if (!loop[block.dwBlockId] || !block.lpHead)
                    continue;
                const auto at = static_cast<int32_t>(block.lpHead - instructions.data());
                if (!RunsAlike(instructions, pc, at))
                    continue;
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

    bool changed = false;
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
        if (branch.operation == LiftedOperation::JUMPXEQK) {
            if (branch.operands.size() < 4 || branch.operands[3].type != LiftedOperandType::ImmediateBool)
                continue;
            branch.operands[3].value.imm.b = !branch.operands[3].value.imm.b;
        }
        branch.operation = *flipped;
        branch.operands[JumpOperand(branch.operation)->first].value.imm.n = *away - at - bias;
        // the threaded jump keeps its operand: an empty arm ahead of an `elseif` left through it
        instructions[skip].operation = LiftedOperation::NOP;
        targeted[*away] = true;
        changed = true;
    }
    return changed;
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
    bool revived = false;
    for (int32_t pc = 1; pc + 1 < size; ++pc) {
        if (instructions[pc].operation != LiftedOperation::JUMP)
            continue;
        const auto target = targetOf(pc);
        int32_t before = pc - 1;
        while (before > 0 && instructions[before].operation == LiftedOperation::NOP)
            --before;
        const auto kind = test(instructions[before]);
        if (!target || *target <= pc + 1 || *target > size || !kind || targetOf(before) != target)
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
    insertMeta(lifted.recoveredCallAt);
    for (auto &[pc, reg] : lifted.upvalueCloses)
        if (pc >= at)
            ++pc;
    if (lifted.lpDeserialized)
        ReencodeLines(*lifted.lpDeserialized, origin, oldSize);
    return true;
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
        for (size_t i = 0; i < a.operands.size(); ++i) {
            const auto &x = a.operands[i], &y = b.operands[i];
            if (x.type != y.type)
                return false;
            if (x.type == LiftedOperandType::Register) {
                if (x.value.reg != y.value.reg)
                    return false;
            } else if (x.type == LiftedOperandType::ImmediateBool) {
                if (x.value.imm.b != y.value.imm.b)
                    return false;
            } else if (x.type != LiftedOperandType::ImmediateNil && x.value.imm.u != y.value.imm.u)
                return false;
        }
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
        std::vector<int32_t> component(count, -1);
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
            if (operand.type == LiftedOperandType::Register)
                mix(hash, operand.value.reg);
            else if (operand.type == LiftedOperandType::ImmediateBool)
                mix(hash, operand.value.imm.b ? 1 : 0);
            else if (operand.type != LiftedOperandType::ImmediateNil)
                mix(hash, operand.value.imm.u);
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
            std::ranges::find(header.successors, realId) == header.successors.end() || !onCycle[headerId])
            continue;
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
            if (!reachesHeader)
                continue;
            for (const uint32_t pred : copyPreds)
                if (RedirectBlockEdge(func, pred, copyId, headerId))
                    return true;
        }
    }
    return false;
}

void ControlFlowAnalyzer::IdentifyStructures(AnalyzedFunction &func) {
    SetDebugFunction(func.lpLiftedFunction);
    const auto threadFlagTests = [&] {
        bool any = false;
        for (int round = 0; round < 32 && ThreadConstantFlagTests(func); ++round) {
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
    normalizePeeledAndEntries();
    const auto runFlagThreadTests = [&] {
        const bool hadLayoutEdge = hasLayoutEdge();
        std::optional<std::vector<LiftedInstruction>> saved;
        if (!hadLayoutEdge)
            saved = func.lpLiftedFunction->instructions;
        if (!threadFlagTests())
            return false;
        if (!hadLayoutEdge && hasLayoutEdge()) {
            func.lpLiftedFunction->instructions = std::move(*saved);
            func.basicBlocks = PartitionBlocks(func.lpLiftedFunction);
            LinkBasicBlocks(func.basicBlocks);
            OptimiseGraphInternal(func.basicBlocks);
            PruneUnreachableBlocks(func.basicBlocks);
            return false;
        }
        return true;
    };
    const auto relayout = [&] {
        if (NormalizeLayout(func)) {
            func.basicBlocks = PartitionBlocks(func.lpLiftedFunction);
            LinkBasicBlocks(func.basicBlocks);
            OptimiseGraphInternal(func.basicBlocks);
            PruneUnreachableBlocks(func.basicBlocks);
        }
    };
    runFlagThreadTests();
    if (SplitIrreducibleEntries(func)) {
        relayout();
        runFlagThreadTests();
        relayout();
    } else {
        relayout();
    }
    if (ThreadFlagLatches(func)) {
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
                if (!sourceHeader)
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
            if (!redirects.empty() || !trampolines.empty()) {
                func.basicBlocks = PartitionBlocks(lifted);
                LinkBasicBlocks(func.basicBlocks);
            }
        }
    }
    this->IdentifyStructuresInternal(func);

    for (auto &f : func.innerFunctions)
        this->IdentifyStructures(f);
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
