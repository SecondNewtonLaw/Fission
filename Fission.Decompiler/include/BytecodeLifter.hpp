#pragma once

#include "InstructionDecoder.hpp"
#include "Luau/Bytecode.h"

#include <cstddef>
#include <libassert/assert.hpp>
#include <optional>
#include <string>
#include <variant>
#include <vector>

struct DeserializedFunction;
struct DeserializedBytecode;

enum class LiftedOperation : uint32_t {
    NOP,
    BREAK,
    LOAD,
    LOADNJUMP,
    MOVE,
    GETGLOBAL,
    SETGLOBAL,
    GETUPVAL,
    SETUPVAL,
    GETIMPORT,
    GETTABLE,
    SETTABLE,
    GETTABLEKS,
    SETTABLEKS,
    GETTABLEN,
    SETTABLEN,
    NEWCLOSURE,
    NAMECALL,
    CALL,
    RETURN,
    JUMP,
    JUMPIF,
    JUMPIFNOT,
    JUMPIFEQ,
    JUMPIFLE,
    JUMPIFLT,
    JUMPIFNOTEQ,
    JUMPIFNOTLE,
    JUMPIFNOTLT,
    ADD,
    SUB,
    MUL,
    DIV,
    MOD,
    POW,
    ADDK,
    SUBK,
    MULK,
    DIVK,
    MODK,
    POWK,
    AND,
    OR,
    ANDK,
    ORK,
    CONCAT,
    NOT,
    MINUS,
    LENGTH,
    NEWTABLE,
    DUPTABLE,
    SETLIST,
    FORNPREP,
    FORNLOOP,
    FORGLOOP,
    FORGPREP_INEXT,
    FORGPREP_NEXT,
    FASTCALL3,
    GETVARARGS,
    DUPCLOSURE,
    PREPVARARGS,
    FASTCALL,
    FASTPCALL,
    CAPTURE,
    SUBRK,
    DIVRK,
    FASTCALL1,
    FASTCALL2,
    FASTCALL2K,
    FORGPREP,
    JUMPXEQK,
    IDIV,
    IDIVK,

    GETUDATAKS,
    SETUDATAKS,
    NAMECALLUDATA,
    NEWCLASSMEMBER,
    CALLFB,
    CMPPROTO,
    NEWCLASS,

    // a branch whose arms only load true/false: dest, the branch's operands, the branch operation, the value when it jumps
    CONDVALUE,

    PHI // phi node on SSA.
};

enum class LiftedOperandType : uint8_t { Register, ImmediateNil, ImmediateInteger, ImmediateBool, ImmediateConstant, ImmediateAux };

struct LiftedOperand {
    LiftedOperandType type;

    union {
        uint8_t reg;

        union {
            int32_t n;
            bool b;
            int32_t k;
            uint32_t u;
        } imm;
    } value;

    int32_t ssaVersion = -1;
};

struct LiftedInstruction {
    LiftedOperation operation;
    int32_t instructionIndex;
    std::vector<LiftedOperand> operands{};
    std::optional<std::string> instructionRemarks = std::nullopt;
};

// CAPTURE carries the bytecode's mode in operands[0]; operands[2], when set, marks a by-reference cell nothing writes once captured,
// which shares exactly what a by-value capture would
inline int32_t EffectiveCaptureMode(const LiftedInstruction &capture) {
    const int32_t mode = capture.operands.empty() ? LCT_VAL : capture.operands[0].value.imm.n;
    return mode == LCT_REF && capture.operands.size() > 2 && capture.operands[2].type == LiftedOperandType::ImmediateBool && capture.operands[2].value.imm.b
               ? LCT_VAL
               : mode;
}

using FrozenConstant = std::variant<std::monostate, bool, double, std::string>;

struct LiftedFunction {
    std::vector<LiftedInstruction> instructions;
    // per upvalue: the constant every closure of this proto captured from a cell nothing writes past its constant declaration
    std::vector<std::optional<FrozenConstant>> frozenUpvalues{};
    std::vector<LiftedFunction> subfunctions;
    std::string name;
    uint8_t numparams;
    DeserializedFunction *lpDeserialized;
    // CLOSEUPVALS lifts to NOP; (instruction index, lowest closed register) marks where captured locals end
    std::vector<std::pair<int32_t, uint8_t>> upvalueCloses{};
    // per instruction: the InlineSourceMap source whose body the compiler inlined there, or -1
    std::vector<int32_t> inlineOrigin{};
    // the compiler inlined this function's body somewhere in the tree
    bool inlinedElsewhere = false;
    // per instruction: its source line, or -1 for code rebuilt from an inlined body
    std::vector<int32_t> inlineLine{};
    // per instruction: index into recoveredCalls of the call rebuilt from an inlined body, or -1
    std::vector<int32_t> recoveredCallAt{};
    // InlineSourceMap source of each rebuilt call
    std::vector<int32_t> recoveredCalls{};
};

class BytecodeLifter {
    // lifts one function's own instructions; subfunctions are attached by LiftDeserializedBytecode.
    LiftedFunction LiftFunctionBytecodeInternal(const DeserializedFunction *function, bool bIsMain = false);

    // AUX words are raw instruction slots without an opcode of their own: they are read as operands and
    // padded with a NOP in the lifted stream. Every read is bounds-checked so a truncated function is
    // rejected as malformed instead of throwing std::out_of_range.
    static uint32_t ReadAuxWord(const DeserializedFunction *function, size_t instructionIndex);

    bool ChildWritesUpvalue(const DeserializedFunction *child, uint32_t upvalue, int depth) const;
    void DemoteFrozenReferenceCaptures(const DeserializedFunction *function, LiftedFunction &lifted) const;

    Fission::InstructionDecoder *lpDecoder = nullptr;

  public:
    BytecodeLifter(Fission::InstructionDecoder *decoder) {
        lpDecoder = decoder;
        ASSERT(lpDecoder != nullptr, "Instruction decoder cannot be nullptr", lpDecoder);
    }

    LiftedFunction LiftDeserializedBytecode(const DeserializedBytecode &bytecode);
};

std::string_view OperationToString(LiftedOperation operation);
std::string GetLuauBuiltinName(LuauBuiltinFunction id);
