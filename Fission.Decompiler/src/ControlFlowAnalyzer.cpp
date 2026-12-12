//
// Created by Dottik on 30/11/2025.
//

#include "ControlFlowAnalyzer.hpp"

#include "DenominatorAnalysis.hpp"
#include "Deserializer.hpp"
#include "SSABuilder.hpp"
#include "SafetyGuard.hpp"

#include <bitset>
#include <boost/unordered/unordered_flat_set.hpp>
#include <functional>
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
            if (const int32_t offset = GetJumpOffset(tailInst); offset < 0 || offset > 1) {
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

    return AnalyzedFunction{lpLiftedFunction, std::move(basicBlocks), {}, {}, std::move(subfuncs), {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}};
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
            for (const uint32_t pred : after.predecessors)
                if (pred < blocks.size() && blocks[pred].lpHead && blocks[pred].lpHead >= header.lpHead && blocks[pred].lpTail <= latch.lpTail)
                    return after.dwBlockId;
            return std::nullopt;
        };
        // a bare jump the loop falls into is the exit only if no break was threaded past it to its target
        std::optional<uint32_t> bareJumpExit;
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
                if (!jumps || blocks[*exit].lpHead != &instructions[next] || blocks[*exit].lpTail != &instructions[next])
                    return exit;
                bareJumpExit = bareJumpExit.value_or(*exit);
            }
            if (!jumps)
                break;
            afterIndex = next + static_cast<size_t>(GetJumpOffset(&instructions[next]));
        }
        return bareJumpExit;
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
        if (known == joinedExits.end())
            known = joinedExits.emplace(key, joinedExitImpl(latch, header)).first;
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
        if (loopExit.has_value()) {
            blk.loopExit = loopExit.value();
            header.loopExit = loopExit.value();
            Explain(blk, "structure: B{} chosen as provisional loop exit; header successor cannot reach latch B{}", *loopExit, blk.dwBlockId);
            Explain(header, "structure: B{} chosen as provisional loop exit; it cannot reach latch B{}", *loopExit, blk.dwBlockId);
        } else {
            Explain(header, "structure: no header successor escapes latch B{}; loop considered infinite", blk.dwBlockId);
        }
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
            for (BasicBlock &cand : blocks) {
                if (!cand.lpTail || cand.lpTail->operation != wantLoop || cand.lpTail->operands.empty())
                    continue;
                if (cand.lpTail->operands[0].value.reg != baseReg)
                    continue;
                // the link pass already paired a shuffled latch that sits before its prep
                if (cand.loopHeader == block.dwBlockId) {
                    latch = &cand;
                    break;
                }
                if (cand.lpTail->instructionIndex <= headerIdx)
                    continue;
                if (!latch || cand.lpTail->instructionIndex < latch->lpTail->instructionIndex)
                    latch = &cand; // nearest FOR*LOOP after this prep with matching base register
            }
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
                        successor.loopLatch = block.dwBlockId;
                        block.loopHeader = successor.dwBlockId;
                        block.dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::RepeatUntilLoop);
                        successor.dwBlockFlags |= static_cast<uint32_t>(LoopBlockFlags::RepeatUntilLoop);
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
                                    if (innermostLatch)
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
                    if (!successor.ifStatementFalse && !successor.ifStatementTrue)
                        continue;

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
                        if (armRunsCode && natural && *natural != *exitArm && reachesBefore(*exitArm, *natural, block.dwBlockId)) {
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
                        for (const LiftedInstruction *instruction = successor.lpHead; instruction && instruction < successor.lpTail; ++instruction)
                            if (instruction->operation != LiftedOperation::NOP)
                                return true;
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
            if ((operation == LiftedOperation::FORNLOOP || operation == LiftedOperation::FORGLOOP) && GetJumpOffset(block.lpTail) > 1) {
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
    // a glue jump several chains share says nothing about where any one of them goes
    const auto resolve = [&](int32_t at) {
        auto target = targetOf(at);
        for (int hops = 0; target && hops < 8 && instructions[*target].operation == LiftedOperation::JUMP && *target != at; ++hops)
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

    // line info is per pc: re-encode it with one absolute line per instruction; local ranges no longer mean anything
    auto *deserialized = lifted->lpDeserialized;
    if (!deserialized->lineinfo.empty() && deserialized->instructions.size() == static_cast<size_t>(size)) {
        const auto lineAt = [&](int32_t pc) {
            const size_t offset = deserialized->abslineinfoOffset + (static_cast<size_t>(pc) >> deserialized->linegaplog2) * sizeof(int);
            if (offset + sizeof(int) > deserialized->lineinfo.size())
                return 0;
            int base = 0;
            std::memcpy(&base, deserialized->lineinfo.data() + offset, sizeof(int));
            return base + deserialized->lineinfo[pc];
        };
        std::vector<int> lines(newSize);
        for (int32_t at = 0; at < newSize; ++at)
            lines[at] = lineAt(origin[at]);
        const size_t absOffset = (static_cast<size_t>(newSize) + 3) & ~static_cast<size_t>(3);
        std::vector<uint8_t> encoded(absOffset + lines.size() * sizeof(int), 0);
        std::memcpy(encoded.data() + absOffset, lines.data(), lines.size() * sizeof(int));
        deserialized->lineinfo = std::move(encoded);
        deserialized->abslineinfoOffset = absOffset;
        deserialized->linegaplog2 = 0;
    }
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
    // every jump entering the copy at `head` enters `to` instead
    const auto retarget = [&](int32_t head, int32_t to, std::optional<int32_t> keep) {
        for (int32_t from = 0; from < size; ++from) {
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
    for (int32_t from = 0; from < size; ++from)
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
            const auto &known = bySignatureEnd[{key, end}];
            const auto &unknown = bySignatureEnd[{key, kUnknown}];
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
            // copies that meet again only at a loop header each end an iteration; merged, one of them would run another's continue
            if (!matched || !keep || keep != drop || *keep <= kept)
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
                    if (!straightTo(join, succ))
                        return true;
                    continue;
                }
                pending.push_back(succ);
            }
        }
    }
    return false;
}

// a reachable branch still tests one of the threaded dispatcher's state registers
static bool DispatchRemains(const AnalyzedFunction &func, const std::bitset<256> &states) {
    const auto &blocks = func.basicBlocks;
    if (blocks.empty())
        return false;
    std::vector<uint8_t> live(blocks.size(), 0);
    std::vector<uint32_t> pending{0};
    live[0] = 1;
    while (!pending.empty()) {
        const uint32_t id = pending.back();
        pending.pop_back();
        const auto *tail = blocks[id].lpTail;
        if (tail && ControlFlowAnalyzer::JumpOperand(tail->operation) && tail->operation != LiftedOperation::JUMP)
            for (const auto &operand : tail->operands)
                if (operand.type == LiftedOperandType::Register && states.test(operand.value.reg))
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
                if (!this->FoldConstantBranches(func, threaded))
                    break;
                folded = true;
                dispatched |= threaded;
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
    if (!HasDispatchCandidate(*lifted)) {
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
        for (int retry = 0; retry < 4 && pending() && this->NormalizeLayout(func, true); ++retry) {
            relaid = true;
            func.basicBlocks = this->PartitionBlocks(lifted);
            this->LinkBasicBlocks(func.basicBlocks);
            passes();
        }
        m_threadingAllowed = false;
        const auto states = m_dispatchStates.find(lifted);
        if (states == m_dispatchStates.end() ? relaid : DispatchRemains(func, states->second) || CrossesJoin(func)) {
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

        std::vector<LiftedOperand> operands{falseLoad->operands[0]};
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
    enum class Kind { Nil, Bool, Number, String, Table } kind;
    bool boolean = false;
    double number = 0;
    const std::string *text = nullptr;
    std::shared_ptr<const FoldTableShape> table{};
    bool Truthy() const { return kind != Kind::Nil && (kind != Kind::Bool || boolean); }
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
        return true;
    case Kind::Bool:
        return boolean == other.boolean;
    case Kind::Number:
        return number == other.number;
    case Kind::String:
        return *text == *other.text;
    case Kind::Table:
        return table == other.table || (table && other.table && table->array == other.table->array && table->fields == other.table->fields);
    }
    return false;
}

bool ControlFlowAnalyzer::FoldConstantBranches(AnalyzedFunction &func, bool &threaded) {
    using Value = FoldValue;
    using State = boost::unordered_flat_map<uint8_t, Value>;
    auto &blocks = func.basicBlocks;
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
    const auto &constants = deserialized->constants;
    const auto immediate = [&](const LiftedOperand &operand) -> std::optional<Value> {
        switch (operand.type) {
        case LiftedOperandType::ImmediateNil:
            return Value{Value::Kind::Nil};
        case LiftedOperandType::ImmediateBool:
            return Value{Value::Kind::Bool, operand.value.imm.b};
        case LiftedOperandType::ImmediateInteger:
            return Value{Value::Kind::Number, false, static_cast<double>(operand.value.imm.n)};
        case LiftedOperandType::ImmediateConstant:
            if (operand.value.imm.k >= 0 && static_cast<size_t>(operand.value.imm.k) < constants.size())
            {
                const auto &data = constants[operand.value.imm.k].constantData;
                if (const auto *number = std::get_if<LuauNumber>(&data))
                    return Value{Value::Kind::Number, false, *number};
                if (const auto *text = std::get_if<LuauString>(&data))
                    return Value{Value::Kind::String, false, 0, text};
            }
            return std::nullopt;
        default:
            return std::nullopt;
        }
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
            return constant ? immediate(*constant) : std::nullopt;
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
        std::vector<uint8_t> state(blocks.size(), 0); // 0 unseen, 1 on the DFS stack, 2 done
        std::vector<std::pair<uint32_t, size_t>> stack{{0, 0}};
        state[0] = 1;
        while (!stack.empty() && !irreducible) {
            auto &[id, next] = stack.back();
            if (next == blocks[id].successors.size()) {
                state[id] = 2;
                stack.pop_back();
                continue;
            }
            const uint32_t succ = blocks[id].successors[next++];
            if (succ >= blocks.size())
                continue;
            if (state[succ] == 1)
                irreducible = !dominates(static_cast<int32_t>(succ), static_cast<int32_t>(id));
            else if (state[succ] == 0) {
                state[succ] = 1;
                stack.emplace_back(succ, 0);
            }
        }
        if (!irreducible && stateRegisters.none() && std::ranges::none_of(blocks, testsCandidates) && std::ranges::none_of(blocks, testsArithmetic))
            return false;
    }

    const auto read = [&](const State &state, const LiftedOperand &operand) -> std::optional<Value> {
        if (operand.type != LiftedOperandType::Register)
            return immediate(operand);
        const auto it = state.find(operand.value.reg);
        return it == state.end() ? std::nullopt : std::optional{it->second};
    };

    const auto tableOf = [](const State &state, const LiftedOperand &operand) -> const Value * {
        if (operand.type != LiftedOperandType::Register)
            return nullptr;
        const auto it = state.find(operand.value.reg);
        return it != state.end() && it->second.kind == Value::Kind::Table ? &it->second : nullptr;
    };
    // a value a fresh table can hold while staying fully known: no nil hole, no table that would share it
    const auto storable = [](const std::optional<Value> &value) { return value && value->kind != Value::Kind::Nil && value->kind != Value::Kind::Table; };
    const auto step = [&](const LiftedInstruction &instruction, State &state) {
        const auto *inst = &instruction;
        const auto &ops = inst->operands;
        const auto operation = inst->operation;
        // a fresh table read anywhere but as the subject of its own length, index or store can be reached from elsewhere
        for (size_t index = 0; index < ops.size(); ++index) {
            if (!tableOf(state, ops[index]))
                continue;
            const bool subject = (index == 1 && (operation == LiftedOperation::LENGTH || operation == LiftedOperation::GETTABLEN ||
                                                 operation == LiftedOperation::GETTABLEKS || operation == LiftedOperation::SETTABLEN ||
                                                 operation == LiftedOperation::SETTABLEKS)) ||
                                 (index == 0 && operation == LiftedOperation::SETLIST) ||
                                 (operation == LiftedOperation::MOVE && ops.size() >= 2 && ops[0].value.reg == ops[1].value.reg);
            if (!subject)
                state.erase(ops[index].value.reg);
        }
        const auto reshape = [&](uint8_t reg, auto &&edit) {
            auto shape = std::make_shared<FoldTableShape>(*state[reg].table);
            if (edit(*shape))
                state[reg].table = std::move(shape);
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
                result = read(state, ops[1]);
            break;
        case LiftedOperation::NOT:
            if (ops.size() >= 2)
                if (const auto value = read(state, ops[1]))
                    result = Value{Value::Kind::Bool, !value->Truthy()};
            break;
        case LiftedOperation::ADD:
        case LiftedOperation::SUB:
        case LiftedOperation::MUL:
        case LiftedOperation::ADDK:
        case LiftedOperation::SUBK:
        case LiftedOperation::MULK:
            if (ops.size() >= 3) {
                const auto lhs = read(state, ops[1]), rhs = read(state, ops[2]);
                if (lhs && rhs && lhs->kind == Value::Kind::Number && rhs->kind == Value::Kind::Number) {
                    const bool add = operation == LiftedOperation::ADD || operation == LiftedOperation::ADDK;
                    const bool sub = operation == LiftedOperation::SUB || operation == LiftedOperation::SUBK;
                    result = Value{Value::Kind::Number, false, add ? lhs->number + rhs->number : sub ? lhs->number - rhs->number : lhs->number * rhs->number};
                }
            }
            break;
        case LiftedOperation::NEWTABLE:
            result = Value{Value::Kind::Table, false, 0, nullptr, std::make_shared<FoldTableShape>()};
            break;
        case LiftedOperation::DUPTABLE: {
            // the template's keys start nil unless the constant carries their values
            const auto k = ops.size() >= 2 && ops[1].type == LiftedOperandType::ImmediateConstant ? ops[1].value.imm.k : -1;
            const auto *layout = k >= 0 && static_cast<size_t>(k) < constants.size() ? std::get_if<LuauTable>(&constants[k].constantData) : nullptr;
            if (!layout)
                break;
            auto shape = std::make_shared<FoldTableShape>();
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
            result = Value{Value::Kind::Table, false, 0, nullptr, std::move(shape)};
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
        case LiftedOperation::GETTABLEKS:
            if (const auto *table = ops.size() >= 3 ? tableOf(state, ops[1]) : nullptr)
                if (const auto key = immediate(ops[2]); key && key->kind == Value::Kind::String) {
                    const auto &fields = table->table->fields;
                    const auto at = std::ranges::lower_bound(fields, *key->text, {}, &std::pair<std::string, FoldValue>::first);
                    result = at != fields.end() && at->first == *key->text ? at->second : Value{Value::Kind::Nil};
                }
            break;
        case LiftedOperation::GETGLOBAL:
        case LiftedOperation::GETUPVAL:
        case LiftedOperation::GETIMPORT:
        case LiftedOperation::GETTABLE:
        case LiftedOperation::NEWCLOSURE:
        case LiftedOperation::DUPCLOSURE:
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
        case LiftedOperation::AND:
        case LiftedOperation::OR:
        case LiftedOperation::ANDK:
        case LiftedOperation::ORK:
        case LiftedOperation::CONCAT:
        case LiftedOperation::MINUS:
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
    const auto decide = [&](const BasicBlock &block, const State &state) -> std::optional<bool> {
        const auto *branch = block.lpTail;
        if (!branch || !isBranch(branch->operation))
            return std::nullopt;
        const auto &ops = branch->operands;
        if (branch->operation == LiftedOperation::JUMPIF || branch->operation == LiftedOperation::JUMPIFNOT) {
            const auto value = ops.empty() ? std::nullopt : read(state, ops[0]);
            return value ? std::optional{value->Truthy() == (branch->operation == LiftedOperation::JUMPIF)} : std::nullopt;
        }
        if (branch->operation == LiftedOperation::JUMPXEQK) {
            if (ops.size() < 4 || ops[3].type != LiftedOperandType::ImmediateBool)
                return std::nullopt;
            const auto lhs = read(state, ops[0]), rhs = immediate(ops[2]);
            return lhs && rhs ? std::optional{(*lhs == *rhs) != ops[3].value.imm.b} : std::nullopt;
        }
        if (ops.size() < 3)
            return std::nullopt;
        const auto lhs = read(state, ops[0]), rhs = read(state, ops[2]);
        if (!lhs || !rhs)
            return std::nullopt;
        if (branch->operation == LiftedOperation::JUMPIFEQ || branch->operation == LiftedOperation::JUMPIFNOTEQ) {
            if (lhs->kind == Value::Kind::Table && rhs->kind == Value::Kind::Table)
                return std::nullopt;
            return (*lhs == *rhs) == (branch->operation == LiftedOperation::JUMPIFEQ);
        }
        if (lhs->kind != Value::Kind::Number || rhs->kind != Value::Kind::Number)
            return std::nullopt;
        if (branch->operation == LiftedOperation::JUMPIFLT || branch->operation == LiftedOperation::JUMPIFNOTLT)
            return (lhs->number < rhs->number) == (branch->operation == LiftedOperation::JUMPIFLT);
        return (lhs->number <= rhs->number) == (branch->operation == LiftedOperation::JUMPIFLE);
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
    std::vector<uint8_t> dirty(blocks.size(), 0);
    dirty[0] = 1;
    for (bool again = true; again;) {
        again = false;
        for (const uint32_t id : order) {
            if (!dirty[id])
                continue;
            dirty[id] = 0;
            Fission::CheckDecompileDeadline();
            const auto &block = blocks[id];
            const State out = transfer(block, *in[id]);
            const auto decision = decide(block, out);
            const LiftedInstruction *takenHead = decision ? block.lpTail + GetJumpOffset(block.lpTail) : nullptr;
            if (!edgeFactKnown[id]) {
                edgeFacts[id] = equalEdge(block);
                edgeFactKnown[id] = 1;
            }
            const auto &fact = edgeFacts[id];
            for (const uint32_t succ : block.successors) {
                if (succ >= blocks.size())
                    continue;
                if (decision && (blocks[succ].lpHead == takenHead) != *decision)
                    continue;
                State withFact;
                const State *edgeState = &out;
                if (fact && blocks[succ].lpHead == fact->head) {
                    withFact = out;
                    withFact[fact->reg] = fact->value;
                    edgeState = &withFact;
                }
                const State &edge = *edgeState;
                auto &target = in[succ];
                bool changed = false;
                if (!target) {
                    target = edge;
                    changed = true;
                } else {
                    changed = boost::unordered::erase_if(*target, [&](const auto &entry) {
                        const auto it = edge.find(entry.first);
                        return it == edge.end() || !(it->second == entry.second);
                    }) != 0;
                }
                if (changed) {
                    dirty[succ] = 1;
                    again |= rank[succ] <= rank[id];
                }
            }
        }
    }

    std::vector<std::bitset<256>> liveIn;
    const auto definesFirst = [](const LiftedInstruction &inst) {
        if (inst.operands.empty() || inst.operands[0].type != LiftedOperandType::Register)
            return false;
        switch (inst.operation) {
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
    // conservative: unknown effects read, only single-register definitions kill; `effective` stands in for the CFG's edges
    const auto readsOf = [&](const LiftedInstruction &inst) {
        std::bitset<256> reads;
        const bool fastcall = inst.operation == LiftedOperation::FASTCALL || inst.operation == LiftedOperation::FASTCALL1 ||
                              inst.operation == LiftedOperation::FASTCALL2 || inst.operation == LiftedOperation::FASTCALL2K ||
                              inst.operation == LiftedOperation::FASTCALL3;
        if (fastcall || definesFirst(inst)) {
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
                if (definesFirst(*inst))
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
    {
        const auto pure = [](const LiftedInstruction &inst) {
            return inst.operation == LiftedOperation::NOP || inst.operation == LiftedOperation::JUMP ||
                   (inst.operation == LiftedOperation::LOAD && inst.operands.size() >= 2 && inst.operands[0].type == LiftedOperandType::Register &&
                    inst.operands[1].type != LiftedOperandType::Register);
        };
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
        for (auto &from : blocks) {
            auto *jump = from.lpTail;
            if (!m_threadingAllowed || stateRegisters.none() || !in[from.dwBlockId] || !jump || jump->operation != LiftedOperation::JUMP || jump->operands.empty() ||
                from.successors.size() != 1 || from.successors[0] >= blocks.size())
                continue;
            const uint32_t entry = from.successors[0];
            if (const auto &first = blocks[entry];
                !first.lpHead || !std::all_of(first.lpHead, first.lpTail, pure) ||
                (isBranch(first.lpTail->operation) ? !testsAmong(first, stateRegisters)
                                                   : !pure(*first.lpTail) || first.successors.size() != 1 || first.successors[0] >= blocks.size()))
                continue;
            State state = transfer(from, *in[from.dwBlockId]);
            std::bitset<256> written;
            uint32_t at = entry;
            size_t decided = 0, steps = 0;
            struct Stop {
                uint32_t block;
                std::bitset<256> written;
            };
            std::vector<Stop> path;
            for (; steps < blocks.size(); ++steps) {
                if (!runs.empty() && runOf[at] != UINT32_MAX && written.none()) {
                    const auto &run = runs[runOf[at]];
                    const uint32_t pos = posInRun[at];
                    auto hit = static_cast<uint32_t>(run.blocks.size());
                    if (const auto known = state.find(runRegister[runOf[at]]); known != state.end()) {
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
                            at = arrival;
                            path.push_back({at, written});
                            steps += missed - 1;
                            continue;
                        }
                    }
                }
                const auto &block = blocks[at];
                if (!block.lpHead || !std::all_of(block.lpHead, block.lpTail, pure))
                    break;
                const auto *tail = block.lpTail;
                uint32_t next = 0;
                if (isBranch(tail->operation)) {
                    if (!testsAmong(block, stateRegisters))
                        break;
                    auto out = transfer(block, state);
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
                    state = std::move(out);
                    ++decided;
                } else if (pure(*tail) && block.successors.size() == 1 && block.successors[0] < blocks.size()) {
                    state = transfer(block, std::move(state));
                    next = block.successors[0];
                } else
                    break;
                for (const auto *inst = block.lpHead; inst <= tail; ++inst)
                    if (inst->operation == LiftedOperation::LOAD)
                        written.set(inst->operands[0].value.reg);
                at = next;
                if (decided)
                    path.push_back({at, written});
                if (at == entry)
                    break;
            }
            if (steps == blocks.size())
                continue;
            // the walk can run on through a state body made of constant stores; stop where everything skipped is dead
            while (!path.empty() && path.back().written.any()) {
                if (liveIn.empty())
                    computeLiveness(nullptr);
                if ((path.back().written & liveIn[path.back().block]).none())
                    break;
                path.pop_back();
            }
            if (path.empty() || path.back().block == entry)
                continue;
            at = path.back().block;
            jump->operands[0].value.imm.n = static_cast<int32_t>(blocks[at].lpHead - jump);
            Explain(from, "optimize: the state this JUMP carries decides the dispatch ahead; threaded to B{}", at);
            changed = true;
            m_flattened = true;
            m_dispatchStates[func.lpLiftedFunction] |= stateRegisters;
        }
        // the reverse, for a dispatcher that stays: a JUMP that skips into one state's body (pre-threaded bytecode) goes back
        // through the dispatch, whose tests land there for the state it carries, so every state body keeps a single entry
        // reads and fresh-table work whose operands are known run nothing; what they write has to be dead where the walk lands
        const auto effectFree = [&](const LiftedInstruction &inst, const State &state) {
            const auto &ops = inst.operands;
            const auto known = [&](size_t index) {
                const auto value = index < ops.size() ? read(state, ops[index]) : std::nullopt;
                return value && value->kind == Value::Kind::Number;
            };
            switch (inst.operation) {
            case LiftedOperation::NOP:
            case LiftedOperation::JUMP:
            case LiftedOperation::MOVE:
            case LiftedOperation::NOT:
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
                return known(1) && known(2);
            case LiftedOperation::LENGTH: {
                const auto value = ops.size() >= 2 ? read(state, ops[1]) : std::nullopt;
                return value && (value->kind == Value::Kind::Table || value->kind == Value::Kind::String);
            }
            case LiftedOperation::GETTABLEN:
            case LiftedOperation::GETTABLEKS:
            case LiftedOperation::SETTABLEN:
            case LiftedOperation::SETTABLEKS:
                return ops.size() >= 2 && tableOf(state, ops[1]);
            case LiftedOperation::SETLIST:
                return !ops.empty() && tableOf(state, ops[0]);
            default:
                return false;
            }
        };
        const auto walkFrom = [&](uint32_t head, const State &state, std::bitset<256> &written, uint32_t stopAt, uint32_t avoid) -> std::optional<uint32_t> {
            size_t decided = 0;
            // most walk heads die on their first instruction, so the copy the walk mutates is taken on first use
            State stepped;
            bool running = false;
            const auto liveState = [&]() -> const State & { return running ? stepped : state; };
            const auto landed = [&](uint32_t at) { return decided ? std::optional{at} : std::nullopt; };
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
                const bool branch = isBranch(tail->operation);
                std::bitset<256> writes;
                bool clean = true;
                for (const auto *inst = block.lpHead; inst <= tail && clean; ++inst) {
                    if (inst == tail && branch)
                        break;
                    if (!effectFree(*inst, liveState())) {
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
                }
                if (!clean)
                    return landed(head);
                uint32_t next = 0;
                if (branch) {
                    const auto decision = decide(block, liveState());
                    if (!decision)
                        return testsAmong(block, stateRegisters) ? std::nullopt : landed(head);
                    const auto *takenHead = tail + GetJumpOffset(tail);
                    const auto it = std::ranges::find_if(block.successors, [&](uint32_t succ) {
                        return succ < blocks.size() && (blocks[succ].lpHead == takenHead) == *decision;
                    });
                    if (it == block.successors.end())
                        return std::nullopt;
                    next = *it;
                    if (testsAmong(block, stateRegisters))
                        ++decided;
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
            const bool branch = isBranch(block.lpTail->operation);
            for (const auto *inst = block.lpHead; inst <= block.lpTail; ++inst) {
                if (inst == block.lpTail && branch)
                    break;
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
                case LiftedOperation::LENGTH:
                case LiftedOperation::GETTABLEN:
                case LiftedOperation::GETTABLEKS:
                case LiftedOperation::SETTABLEN:
                case LiftedOperation::SETTABLEKS:
                case LiftedOperation::SETLIST:
                    break;
                case LiftedOperation::LOAD:
                    if (!pure(*inst))
                        return false;
                    break;
                default:
                    return false;
                }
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
            if (jumps && !dispatchHeads) {
                dispatchHeads.emplace();
                for (const auto &head : blocks)
                    if (head.lpHead && testsAmong(head, stateRegisters) &&
                        std::ranges::any_of(head.predecessors, [&](uint32_t pred) { return pred < blocks.size() && blocks[pred].lpHead > head.lpHead; }))
                        dispatchHeads->push_back(head.dwBlockId);
                // of the heads that land, the one latest in the code wins, so the first landing in this order settles it
                std::ranges::sort(*dispatchHeads, std::greater{}, [&](uint32_t id) { return blocks[id].lpHead; });
            }
            static const std::vector<uint32_t> noHeads;
            for (const uint32_t headId : jumps ? *dispatchHeads : noHeads) {
                const auto &head = blocks[headId];
                if (head.dwBlockId == target || !headReaches(headId, target))
                    continue;
                std::bitset<256> written;
                if (walkFrom(head.dwBlockId, state, written, target, from.dwBlockId) != target)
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
            if (!via) {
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
        if (!in[id] && !testsConstants(block))
            continue;
        const bool stateTest = in[id] && m_dispatchStates.contains(func.lpLiftedFunction) && testsAmong(block, stateRegisters);
        const bool gated = irreducible || testsScratch(block) || (in[id] && testsAmong(block, liveScratch)) || stateTest || testsConstants(block);
        if (!gated && effective.empty())
            continue;
        const auto decision = decide(block, transfer(block, in[id] ? *in[id] : State{}));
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
        std::ranges::none_of(blocks, [&](const BasicBlock &block) { return in[block.dwBlockId] && testsScratch(block); })) {
        for (auto &instruction : func.lpLiftedFunction->instructions) {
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
                std::ranges::all_of(instruction.operands, [&](const LiftedOperand &operand) {
                    return operand.type != LiftedOperandType::Register || scratch.test(operand.value.reg);
                })) {
                instruction.operation = LiftedOperation::NOP;
                instruction.operands.clear();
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
    // a latch operand names the word before the body, as NormalizeLayout reads it
    const auto latchBias = [](LiftedOperation operation) { return operation == LiftedOperation::FORNLOOP || operation == LiftedOperation::FORGLOOP ? 1 : 0; };
    const auto fallsThrough = [](LiftedOperation operation) {
        return operation != LiftedOperation::JUMP && operation != LiftedOperation::LOADNJUMP && operation != LiftedOperation::RETURN;
    };

    std::vector<LiftedInstruction> appended;
    std::vector<int32_t> origin;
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
        if (!loopsBack || !pending.empty() || words > regionBudget || static_cast<size_t>(size) + appended.size() + words > budget)
            continue;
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
            const auto jump = JumpOperand(instruction.operation);
            if (!jump || instruction.operands.size() <= jump->first)
                continue;
            const auto at = size + static_cast<int32_t>(index);
            const auto glued = std::ranges::find(glue, index, &std::pair<size_t, int32_t>::first);
            const int32_t oldTarget = glued != glue.end() ? glued->second
                                                          : origin[index] + instruction.operands[jump->first].value.imm.n + jump->second + latchBias(instruction.operation);
            instruction.operands[jump->first].value.imm.n = mapped(oldTarget) - at - jump->second - latchBias(instruction.operation);
        }
        redirects.emplace_back(pcOf(blocks[fromId].lpTail), copyOf.at(pcOf(blocks[targetId].lpHead)));
        if (!JumpOperand(blocks[fromId].lpTail->operation)) {
            redirects.pop_back();
            appended.resize(first);
            origin.resize(first);
            continue;
        }
        Explain(blocks[fromId], "optimize: this threaded JUMP enters a state body its dispatch arm also enters; given a copy of its own");
    }
    if (redirects.empty())
        return false;
    for (const auto &[jumpAt, copy] : redirects) {
        auto &entry = instructions[jumpAt];
        const auto jump = *JumpOperand(entry.operation);
        entry.operands[jump.first].value.imm.n = copy - jumpAt - jump.second - latchBias(entry.operation);
    }
    const auto extend = [&](std::vector<int32_t> &table) {
        if (table.size() != static_cast<size_t>(size))
            return;
        for (const int32_t source : origin)
            table.push_back(source < 0 ? -1 : table[source]);
    };
    extend(lifted->inlineOrigin);
    extend(lifted->recoveredCallAt);
    auto closes = lifted->upvalueCloses;
    std::ranges::stable_sort(closes, {}, [](const auto &close) { return close.first; });
    for (size_t index = 0; index < origin.size(); ++index)
        for (const auto &[pc, reg] : std::ranges::equal_range(closes, origin[index], {}, [](const auto &close) { return close.first; }))
            lifted->upvalueCloses.emplace_back(size + static_cast<int32_t>(index), reg);
    std::ranges::sort(lifted->upvalueCloses);
    for (size_t index = 0; index < appended.size(); ++index)
        appended[index].instructionIndex = size + static_cast<int32_t>(index);
    instructions.insert(instructions.end(), std::make_move_iterator(appended.begin()), std::make_move_iterator(appended.end()));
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

void ControlFlowAnalyzer::IdentifyStructures(AnalyzedFunction &func) {
    SetDebugFunction(func.lpLiftedFunction);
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
                std::string cmt = *current->instructionRemarks;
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
