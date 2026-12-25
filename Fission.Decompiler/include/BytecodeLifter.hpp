#pragma once

#include "InstructionDecoder.hpp"
#include "Luau/Bytecode.h"
#include "OperandList.hpp"

#include <cstddef>
#include <format>
#include <libassert/assert.hpp>
#include <memory>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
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

inline bool IsFastCall(LiftedOperation op) {
    return op == LiftedOperation::FASTCALL || op == LiftedOperation::FASTCALL1 || op == LiftedOperation::FASTCALL2 || op == LiftedOperation::FASTCALL2K ||
           op == LiftedOperation::FASTCALL3;
}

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

    // the bits `type` gives a meaning; the union's other bytes hold whatever was there before
    uint32_t Payload() const {
        switch (type) {
        case LiftedOperandType::Register:
            return value.reg;
        case LiftedOperandType::ImmediateNil:
            return 0;
        case LiftedOperandType::ImmediateBool:
            return value.imm.b;
        default:
            return value.imm.u;
        }
    }
    // equal but for the SSA version
    bool Matches(const LiftedOperand &other) const { return type == other.type && Payload() == other.Payload(); }
};

using OperandList = InlineList<LiftedOperand, 4>;

// An IR note printed beside an instruction: a string literal, or text it owns.
class InstructionRemark {
  public:
    InstructionRemark() = default;
    template <size_t Size> InstructionRemark(const char (&literal)[Size]) : m_literal(literal) {}
    InstructionRemark(std::string text) : m_owned(std::make_unique<std::string>(std::move(text))) {}
    InstructionRemark(const InstructionRemark &other) : m_literal(other.m_literal), m_owned(other.m_owned ? std::make_unique<std::string>(*other.m_owned) : nullptr) {}
    InstructionRemark(InstructionRemark &&) noexcept = default;
    InstructionRemark &operator=(const InstructionRemark &other) { return *this = InstructionRemark{other}; }
    InstructionRemark &operator=(InstructionRemark &&) noexcept = default;

    explicit operator bool() const { return m_literal || m_owned; }
    std::string_view operator*() const { return m_owned ? std::string_view{*m_owned} : std::string_view{m_literal}; }
    void reset() { *this = InstructionRemark{}; }

  private:
    const char *m_literal = nullptr;
    std::unique_ptr<std::string> m_owned;
};

struct LiftedInstruction {
    LiftedOperation operation;
    int32_t instructionIndex;
    OperandList operands{};
    InstructionRemark instructionRemarks{};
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
    // nothing reads the closure as compiled, so every call to it was inlined
    bool onlyInlined = false;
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

    // text for a remark, written only when remarks are kept
    class RemarkText {
      public:
        explicit RemarkText(bool keep) {
            if (keep)
                m_stream.emplace();
        }
        template <typename T> RemarkText &operator<<(const T &value) {
            if (m_stream)
                *m_stream << value;
            return *this;
        }
        InstructionRemark str() const { return m_stream ? InstructionRemark{m_stream->str()} : InstructionRemark{}; }

      private:
        std::optional<std::ostringstream> m_stream;
    };
    template <typename... Args> InstructionRemark Remark(std::format_string<Args...> format, Args &&...args) const {
        return m_remarks ? InstructionRemark{std::format(format, std::forward<Args>(args)...)} : InstructionRemark{};
    }

    Fission::InstructionDecoder *lpDecoder = nullptr;
    bool m_remarks = true;

  public:
    // `remarks`: note what each instruction does, for printed IR
    BytecodeLifter(Fission::InstructionDecoder *decoder, bool remarks = true) : m_remarks(remarks) {
        lpDecoder = decoder;
        ASSERT(lpDecoder != nullptr, "Instruction decoder cannot be nullptr", lpDecoder);
    }

    LiftedFunction LiftDeserializedBytecode(const DeserializedBytecode &bytecode, bool apart = false);
};

std::string_view OperationToString(LiftedOperation operation);
std::string GetLuauBuiltinName(LuauBuiltinFunction id);
