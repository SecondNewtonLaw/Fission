//
// Created by Dottik on 22/12/2026.
//

#pragma once

#include "Analysis/ProgramEquivalence.hpp"
#include "BytecodeLifter.hpp"
#include "SSABuilder.hpp"

#include <bit>
#include <bitset>
#include <cstdint>

namespace Fission {

// Whether two numbers are one value: a NaN is itself, and 0 is not -0.
inline bool SameNumber(double a, double b) { return std::bit_cast<uint64_t>(a) == std::bit_cast<uint64_t>(b); }

// Whether the operation may run code of the program's own, a metamethod included. What a FASTCALL does counts at its CALL.
// `plainEnvironment`: shown that no metatable sits on the globals.
inline bool RunsUserCode(LiftedOperation operation, bool plainEnvironment = false) {
    switch (operation) {
    case LiftedOperation::NOP:
    case LiftedOperation::LOAD:
    case LiftedOperation::LOADNJUMP:
    case LiftedOperation::MOVE:
    case LiftedOperation::GETUPVAL:
    case LiftedOperation::SETUPVAL:
    case LiftedOperation::NEWCLOSURE:
    case LiftedOperation::DUPCLOSURE:
    case LiftedOperation::CAPTURE:
    case LiftedOperation::NEWTABLE:
    case LiftedOperation::DUPTABLE:
    case LiftedOperation::SETLIST:
    case LiftedOperation::RETURN:
    case LiftedOperation::JUMP:
    case LiftedOperation::JUMPIF:
    case LiftedOperation::JUMPIFNOT:
    case LiftedOperation::JUMPXEQK:
    case LiftedOperation::AND:
    case LiftedOperation::OR:
    case LiftedOperation::ANDK:
    case LiftedOperation::ORK:
    case LiftedOperation::NOT:
    case LiftedOperation::GETVARARGS:
    case LiftedOperation::PREPVARARGS:
    case LiftedOperation::FORNPREP:
    case LiftedOperation::FORNLOOP:
    case LiftedOperation::FORGPREP_INEXT:
    case LiftedOperation::FORGPREP_NEXT:
    case LiftedOperation::FASTCALL:
    case LiftedOperation::FASTCALL1:
    case LiftedOperation::FASTCALL2:
    case LiftedOperation::FASTCALL2K:
    case LiftedOperation::FASTCALL3:
    case LiftedOperation::FASTPCALL:
    case LiftedOperation::PHI:
        return false;
    case LiftedOperation::GETGLOBAL:
    case LiftedOperation::SETGLOBAL:
        return !plainEnvironment;
    default:
        return true;
    }
}

inline bool MayRaise(LiftedOperation operation) {
    return RunsUserCode(operation) || operation == LiftedOperation::FORNPREP || operation == LiftedOperation::FORGPREP_INEXT ||
           operation == LiftedOperation::FORGPREP_NEXT;
}

// Every register the instruction may read, up to the last one where it reads to the top of the stack.
inline std::bitset<256> RegistersRead(const LiftedInstruction &instruction) {
    std::bitset<256> read;
    (void)ReadsAny(instruction, [&](uint8_t reg) {
        read.set(reg);
        return false;
    });
    return read;
}

// Every register that may not hold what it held before: a call's frame sits over all from its base up. For those surely written,
// ask SSABuilder.
inline std::bitset<256> RegistersChanged(const LiftedInstruction &instruction) {
    std::bitset<256> changed;
    const auto &ops = instruction.operands;
    const auto range = [&](int32_t first, int32_t end) {
        for (int32_t reg = first; reg < end && reg < 256; ++reg)
            changed.set(static_cast<size_t>(reg));
    };
    SSABuilder::ForEachWrite(instruction, [&](int reg) { range(reg, reg + 1); });
    if (ops.empty() || ops[0].type != LiftedOperandType::Register)
        return changed;
    const int32_t base = ops[0].value.reg;
    switch (instruction.operation) {
    case LiftedOperation::CALL:
    case LiftedOperation::CALLFB:
        range(base, 256);
        break;
    case LiftedOperation::GETVARARGS:
        range(base, ops.size() > 1 && ops[1].value.imm.n > 0 ? base + ops[1].value.imm.n - 1 : 256);
        break;
    // joins and converts in place
    case LiftedOperation::CONCAT:
        if (ops.size() > 2)
            range(ops[1].value.reg, ops[2].value.reg + 1);
        break;
    // the bounds become numbers, and `__iter` replaces what the loop runs over
    case LiftedOperation::FORNPREP:
    case LiftedOperation::FORGPREP:
    case LiftedOperation::FORGPREP_INEXT:
    case LiftedOperation::FORGPREP_NEXT:
        range(base, base + 3);
        break;
    case LiftedOperation::FORGLOOP:
        range(base + 2, 256);
        break;
    default:
        break;
    }
    return changed;
}

} // namespace Fission
