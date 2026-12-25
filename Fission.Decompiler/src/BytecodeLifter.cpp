#include "BytecodeLifter.hpp"

#include "Analysis/InstructionEffects.hpp"
#include "ControlFlowAnalyzer.hpp"
#include "Deserializer.hpp"
#include "LuauIdentifiers.hpp"
#include "SSABuilder.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <array>
#include <bitset>
#include <libassert/assert.hpp>
#include <sstream>
#include <unordered_map>
#include <unordered_set>

std::string GetLuauBuiltinName(LuauBuiltinFunction id) {
    switch (id) {
    case LBF_NONE:
        return "none";
    case LBF_ASSERT:
        return "assert";
    case LBF_MATH_ABS:
        return "math.abs";
    case LBF_MATH_ACOS:
        return "math.acos";
    case LBF_MATH_ASIN:
        return "math.asin";
    case LBF_MATH_ATAN2:
        return "math.atan2";
    case LBF_MATH_ATAN:
        return "math.atan";
    case LBF_MATH_CEIL:
        return "math.ceil";
    case LBF_MATH_COSH:
        return "math.cosh";
    case LBF_MATH_COS:
        return "math.cos";
    case LBF_MATH_DEG:
        return "math.deg";
    case LBF_MATH_EXP:
        return "math.exp";
    case LBF_MATH_FLOOR:
        return "math.floor";
    case LBF_MATH_FMOD:
        return "math.fmod";
    case LBF_MATH_FREXP:
        return "math.frexp";
    case LBF_MATH_LDEXP:
        return "math.ldexp";
    case LBF_MATH_LOG10:
        return "math.log10";
    case LBF_MATH_LOG:
        return "math.log";
    case LBF_MATH_MAX:
        return "math.max";
    case LBF_MATH_MIN:
        return "math.min";
    case LBF_MATH_MODF:
        return "math.modf";
    case LBF_MATH_POW:
        return "math.pow";
    case LBF_MATH_RAD:
        return "math.rad";
    case LBF_MATH_SINH:
        return "math.sinh";
    case LBF_MATH_SIN:
        return "math.sin";
    case LBF_MATH_SQRT:
        return "math.sqrt";
    case LBF_MATH_TANH:
        return "math.tanh";
    case LBF_MATH_TAN:
        return "math.tan";
    case LBF_BIT32_ARSHIFT:
        return "bit32.arshift";
    case LBF_BIT32_BAND:
        return "bit32.band";
    case LBF_BIT32_BNOT:
        return "bit32.bnot";
    case LBF_BIT32_BOR:
        return "bit32.bor";
    case LBF_BIT32_BXOR:
        return "bit32.bxor";
    case LBF_BIT32_BTEST:
        return "bit32.btest";
    case LBF_BIT32_EXTRACT:
        return "bit32.extract";
    case LBF_BIT32_LROTATE:
        return "bit32.lrotate";
    case LBF_BIT32_LSHIFT:
        return "bit32.lshift";
    case LBF_BIT32_REPLACE:
        return "bit32.replace";
    case LBF_BIT32_RROTATE:
        return "bit32.rrotate";
    case LBF_BIT32_RSHIFT:
        return "bit32.rshift";
    case LBF_TYPE:
        return "type";
    case LBF_STRING_BYTE:
        return "string.byte";
    case LBF_STRING_CHAR:
        return "string.char";
    case LBF_STRING_LEN:
        return "string.len";
    case LBF_TYPEOF:
        return "typeof";
    case LBF_STRING_SUB:
        return "string.sub";
    case LBF_MATH_CLAMP:
        return "math.clamp";
    case LBF_MATH_SIGN:
        return "math.sign";
    case LBF_MATH_ROUND:
        return "math.round";
    case LBF_RAWSET:
        return "rawset";
    case LBF_RAWGET:
        return "rawget";
    case LBF_RAWEQUAL:
        return "rawequal";
    case LBF_TABLE_INSERT:
        return "table.insert";
    case LBF_TABLE_UNPACK:
        return "table.unpack";
    case LBF_VECTOR:
        return "Vector3.new";
    case LBF_BIT32_COUNTLZ:
        return "bit32.countlz";
    case LBF_BIT32_COUNTRZ:
        return "bit32.countrz";
    case LBF_SELECT_VARARG:
        return "select";
    case LBF_RAWLEN:
        return "rawlen";
    case LBF_BIT32_EXTRACTK:
        return "bit32.extract"; // extractk maps to extract
    case LBF_GETMETATABLE:
        return "getmetatable";
    case LBF_SETMETATABLE:
        return "setmetatable";
    case LBF_TONUMBER:
        return "tonumber";
    case LBF_TOSTRING:
        return "tostring";
    case LBF_BIT32_BYTESWAP:
        return "bit32.byteswap";
    case LBF_BUFFER_READI8:
        return "buffer.readi8";
    case LBF_BUFFER_READU8:
        return "buffer.readu8";
    case LBF_BUFFER_WRITEU8:
        return "buffer.writeu8";
    case LBF_BUFFER_READI16:
        return "buffer.readi16";
    case LBF_BUFFER_READU16:
        return "buffer.readu16";
    case LBF_BUFFER_WRITEU16:
        return "buffer.writeu16";
    case LBF_BUFFER_READI32:
        return "buffer.readi32";
    case LBF_BUFFER_READU32:
        return "buffer.readu32";
    case LBF_BUFFER_WRITEU32:
        return "buffer.writeu32";
    case LBF_BUFFER_READF32:
        return "buffer.readf32";
    case LBF_BUFFER_WRITEF32:
        return "buffer.writef32";
    case LBF_BUFFER_READF64:
        return "buffer.readf64";
    case LBF_BUFFER_WRITEF64:
        return "buffer.writef64";
    case LBF_VECTOR_MAGNITUDE:
        return "vector.magnitude";
    case LBF_VECTOR_NORMALIZE:
        return "vector.normalize";
    case LBF_VECTOR_CROSS:
        return "vector.cross";
    case LBF_VECTOR_DOT:
        return "vector.dot";
    case LBF_VECTOR_FLOOR:
        return "vector.floor";
    case LBF_VECTOR_CEIL:
        return "vector.ceil";
    case LBF_VECTOR_ABS:
        return "vector.abs";
    case LBF_VECTOR_SIGN:
        return "vector.sign";
    case LBF_VECTOR_CLAMP:
        return "vector.clamp";
    case LBF_VECTOR_MIN:
        return "vector.min";
    case LBF_VECTOR_MAX:
        return "vector.max";
    case LBF_MATH_LERP:
        return "math.lerp";
    case LBF_VECTOR_LERP:
        return "vector.lerp";
    case LBF_MATH_ISNAN:
        return "math.isnan";
    case LBF_MATH_ISINF:
        return "math.isinf";
    case LBF_MATH_ISFINITE:
        return "math.isfinite";
    case LBF_BUFFER_READVECTORF32X2:
        return "buffer.readvectorf32x2";
    case LBF_BUFFER_READVECTORF32X3:
        return "buffer.readvectorf32x3";
    case LBF_BUFFER_READVECTORF32X4:
        return "buffer.readvectorf32x4";
    case LBF_BUFFER_WRITEVECTORF32X2:
        return "buffer.writevectorf32x2";
    case LBF_BUFFER_WRITEVECTORF32X3:
        return "buffer.writevectorf32x3";
    case LBF_BUFFER_WRITEVECTORF32X4:
        return "buffer.writevectorf32x4";
    default:
        return std::format("Unknown_BFID_{}", static_cast<int>(id));
    }
}

static bool IsGlobalNameConstant(const LuauConstant &constant) {
    return constant.kType == LUA_TSTRING && std::holds_alternative<std::string>(constant.constantData) &&
           Fission::IsValidLuauIdentifier(std::get<std::string>(constant.constantData));
}

static const LuauConstant &ConstantAt(const DeserializedFunction *function, uint32_t index) {
    if (index >= function->constants.size())
        throw Fission::DecompilerError(std::format("malformed bytecode: K{} is outside the constant pool", index));
    return function->constants[index];
}

// The constant naming a field or method; the userdata forms keep a runtime cache in the upper half of AUX.
static int32_t NameConstant(const DeserializedFunction *function, uint8_t opCode, uint32_t aux) {
    const bool cached = opCode == LOP_GETUDATAKS || opCode == LOP_SETUDATAKS || opCode == LOP_NAMECALLUDATA;
    const uint32_t index = cached ? LUAU_INSN_AUX_KV16(aux) : aux;
    if (ConstantAt(function, index).kType != LUA_TSTRING)
        throw Fission::DecompilerError(std::format("malformed bytecode: field or method name K{} is not a string", index));
    return static_cast<int32_t>(index);
}

static bool IsTest(LiftedOperation operation) {
    switch (operation) {
    case LiftedOperation::JUMPIF:
    case LiftedOperation::JUMPIFNOT:
    case LiftedOperation::JUMPIFEQ:
    case LiftedOperation::JUMPIFNOTEQ:
    case LiftedOperation::JUMPIFLE:
    case LiftedOperation::JUMPIFNOTLE:
    case LiftedOperation::JUMPIFLT:
    case LiftedOperation::JUMPIFNOTLT:
    case LiftedOperation::JUMPXEQK:
        return true;
    default:
        return false;
    }
}

// A jump right behind a multret producer to the RETURN taking its results returns where it stands: sharing the RETURN ties it to one producer.
static void ReturnBehindProducers(std::vector<LiftedInstruction> &code) {
    const auto size = static_cast<int64_t>(code.size());
    bool behind = false;
    for (int64_t at = 0; at < size; ++at) {
        auto &jump = code[at];
        if (jump.operation == LiftedOperation::NOP)
            continue;
        const bool leaves = behind && jump.operation == LiftedOperation::JUMP;
        behind = SSABuilder::IsMultret(jump);
        if (!leaves)
            continue;
        int64_t target = at + jump.operands[0].value.imm.n;
        for (int hops = 0; hops < 64 && target >= 0 && target < size; ++hops) {
            if (code[target].operation == LiftedOperation::NOP)
                ++target;
            else if (code[target].operation == LiftedOperation::JUMP)
                target += code[target].operands[0].value.imm.n;
            else
                break;
        }
        if (target < 0 || target >= size || code[target].operation != LiftedOperation::RETURN || code[target].operands[1].value.imm.n != 0)
            continue;
        jump.operation = LiftedOperation::RETURN;
        jump.operands = code[target].operands;
        jump.instructionRemarks.reset();
    }
}

uint32_t BytecodeLifter::ReadAuxWord(const DeserializedFunction *function, size_t instructionIndex) {
    if (instructionIndex + 1 >= function->instructions.size()) {
        const auto opCode = LUAU_INSN_OP(function->instructions[instructionIndex].instruction);
        throw Fission::DecompilerError(
            std::format("malformed bytecode: opcode {} at instruction {} is missing its AUX word", static_cast<int>(opCode), instructionIndex)
        );
    }

    return function->instructions[instructionIndex + 1].instruction;
}

// Tells the returns of nothing that were written from the copies of the function's last one that jumps to it become. A copy keeps the line
// of what runs before it. Where such a jump is still a jump, nothing was copied.
static void MarkWrittenReturns(const DeserializedFunction *function, std::vector<LiftedInstruction> &code) {
    const auto returnsNothing = [](const LiftedInstruction &instruction) {
        return instruction.operation == LiftedOperation::RETURN && instruction.operands[1].value.imm.n == 1;
    };
    const auto mark = [](LiftedInstruction &instruction, const bool copied) {
        instruction.operands.resize(3);
        instruction.operands[2].type = LiftedOperandType::ImmediateBool;
        instruction.operands[2].value.imm.b = copied;
    };
    const auto size = static_cast<int32_t>(code.size());
    if (function->lineinfo.empty()) {
        if (std::ranges::any_of(code, [&](const LiftedInstruction &jump) {
                return jump.operation == LiftedOperation::JUMP &&
                       code[jump.instructionIndex + jump.operands[0].value.imm.n].operation == LiftedOperation::RETURN;
            }))
            for (auto &instruction : code)
                if (returnsNothing(instruction))
                    mark(instruction, &instruction == &code.back());
        return;
    }
    const auto lineOf = [&](int32_t at) { return function->LineAt(at).value_or(-1); };
    const auto targetOf = [&](int32_t at) {
        const auto operand = ControlFlowAnalyzer::JumpOperand(code[at].operation);
        return operand && code[at].operands.size() > operand->first ? at + static_cast<int32_t>(code[at].operands[operand->first].value.imm.n) + operand->second
                                                                    : at;
    };
    // the last test that passes over all code up to each place
    std::vector<int32_t> testPast(code.size() + 1, -1);
    for (int32_t at = 0; at < size; ++at)
        if (const int32_t target = IsTest(code[at].operation) ? targetOf(at) : at; target > at && target <= size)
            testPast[target] = at;
    // `if c then ... <return> end` on one line
    const auto closesLine = [&](int32_t at) {
        return returnsNothing(code[at]) && testPast[at + 1] >= 0 && lineOf(testPast[at + 1]) == lineOf(at) && (at + 1 == size || lineOf(at + 1) > lineOf(at));
    };
    // behind arms on one line each a chain goes on with a test, or closes with one more line
    const auto goesOn = [&](int32_t at) {
        constexpr int32_t kLongestRest = 4096;
        int32_t reach = at + 1;
        bool more = false;
        for (int32_t rest = at + 1; rest < size && rest - at < kLongestRest; ++rest) {
            if (reach <= rest && returnsNothing(code[rest]))
                return false;
            reach = (std::max)(reach, targetOf(rest));
            if (lineOf(rest) == lineOf(rest - 1))
                continue;
            int32_t last = rest;
            while (last + 1 < size && lineOf(last + 1) == lineOf(rest))
                ++last;
            if (closesLine(last))
                continue;
            if (more)
                return true;
            for (int32_t inLine = rest; inLine <= last; ++inLine)
                if (IsTest(code[inLine].operation))
                    return false;
            more = true;
        }
        return false;
    };
    for (int32_t at = 0; at < size; ++at) {
        if (!returnsNothing(code[at]) || lineOf(at) < 0)
            continue;
        int32_t before = at - 1;
        while (before >= 0 && code[before].operation == LiftedOperation::NOP)
            --before;
        const bool written = (before >= 0 && IsTest(code[before].operation)) || lineOf(at) != lineOf(at - 1) || (closesLine(at) && goesOn(at));
        mark(code[at], at + 1 == size || !written);
    }
}

LiftedFunction BytecodeLifter::LiftFunctionBytecodeInternal(const DeserializedFunction *function, bool bIsMain) {
    DEBUG_ASSERT(function != nullptr);
    LiftedFunction liftedFunction{};
    liftedFunction.numparams = function->numparams;
    liftedFunction.lpDeserialized = const_cast<DeserializedFunction *>(function);

    if (function->debugName)
        liftedFunction.name = *function->debugName;
    else {
        if (bIsMain)
            liftedFunction.name = "_start";
        else
            liftedFunction.name = std::format("f{}", function->bytecodeId);
    }

    liftedFunction.instructions.reserve(function->instructions.size()); // on average, 1 Fission IR instruction = 1 Luau bytecode instruction

    // AUX words are part of the preceding instruction. A jump into one executes half an instruction on
    // the real VM, so it is malformed; record them before the decode loop.
    std::unordered_set<size_t> auxiliaryWords;
    bool preparedVarargs = false;
    const DeserializedFunction *capturingChild = nullptr;
    uint32_t captureIndex = 0;
    // SETUPVAL B operands per child proto; protos and their instruction streams are immutable during the lift
    std::unordered_map<const DeserializedFunction *, std::unordered_set<uint32_t>> byValueSetUpvals;
    for (size_t pc = 0; pc < function->instructions.size();) {
        const LuauInstruction raw{lpDecoder->DecodeInstruction(function->instructions[pc].instruction)};
        const size_t size = raw.GetOpCodeSize();
        // A truncated tail is reported by the lift loop with its own diagnostic; stop scanning here.
        if (size == 0 || pc + size > function->instructions.size())
            break;
        for (size_t aux = 1; aux < size; ++aux)
            auxiliaryWords.insert(pc + aux);

        const auto op = static_cast<LuauOpcode>(raw.GetOpCode());
        const auto b = raw.GetABCOperand(LuauInstruction::LuauOperand::B), c = raw.GetABCOperand(LuauInstruction::LuauOperand::C);
        if (op == LOP_PREPVARARGS && pc == 0)
            preparedVarargs = true;
        if (op == LOP_GETVARARGS && !preparedVarargs)
            throw Fission::DecompilerError(std::format("malformed bytecode: GETVARARGS at pc {} in a function without PREPVARARGS", pc));
        if (op == LOP_CONCAT && b > c)
            throw Fission::DecompilerError(std::format("malformed bytecode: CONCAT at pc {} has an inverted register range", pc));

        // FORxLOOP jumps back to the body. A target on the preparation instruction re-runs the
        // iterator/range setup instead, which the compiler never emits and the VM only defines
        // through whatever the previous iteration left in the control registers.
        if (op == LOP_FORGLOOP || op == LOP_FORNLOOP) {
            const int target = Luau::getJumpTarget(raw.instruction, static_cast<uint32_t>(pc));
            if (target >= 0 && static_cast<size_t>(target) < function->instructions.size()) {
                const auto targetOp =
                    static_cast<LuauOpcode>(LuauInstruction{lpDecoder->DecodeInstruction(function->instructions[target].instruction)}.GetOpCode());
                if (targetOp == LOP_FORGPREP || targetOp == LOP_FORGPREP_NEXT || targetOp == LOP_FORGPREP_INEXT || targetOp == LOP_FORNPREP)
                    throw Fission::DecompilerError(std::format("malformed bytecode: loop back edge at pc {} targets loop preparation", pc));
            }
        }

        // the VM keeps a by-value capture inline in the closure; a SETUPVAL on it writes through a non-pointer
        if (op == LOP_NEWCLOSURE || op == LOP_DUPCLOSURE) {
            const auto d = raw.GetD();
            capturingChild = nullptr;
            captureIndex = 0;
            if (op == LOP_NEWCLOSURE && d >= 0 && static_cast<size_t>(d) < function->subfunctions.size())
                capturingChild = function->subfunctions[d];
            else if (op == LOP_DUPCLOSURE && d >= 0 && static_cast<size_t>(d) < function->constants.size() &&
                     std::holds_alternative<LuauProto>(function->constants[d].constantData))
                capturingChild = std::get<LuauProto>(function->constants[d].constantData);
        } else if (op == LOP_CAPTURE && capturingChild) {
            if (raw.GetABCOperand(LuauInstruction::LuauOperand::A) == LCT_VAL) {
                auto at = byValueSetUpvals.find(capturingChild);
                if (at == byValueSetUpvals.end()) {
                    std::unordered_set<uint32_t> setUpvals;
                    for (size_t childPc = 0; childPc < capturingChild->instructions.size();) {
                        const LuauInstruction child{lpDecoder->DecodeInstruction(capturingChild->instructions[childPc].instruction)};
                        if (child.GetOpCode() == LOP_SETUPVAL)
                            setUpvals.insert(child.GetABCOperand(LuauInstruction::LuauOperand::B));
                        childPc += std::max<size_t>(child.GetOpCodeSize(), 1);
                    }
                    at = byValueSetUpvals.emplace(capturingChild, std::move(setUpvals)).first;
                }
                if (at->second.contains(captureIndex))
                    throw Fission::DecompilerError(std::format("malformed bytecode: SETUPVAL writes upvalue {} captured by value", captureIndex));
            }
            ++captureIndex;
        } else {
            capturingChild = nullptr;
        }
        pc += size;
    }

    for (size_t currentIndex = 0; currentIndex < function->instructions.size();) {
        Fission::CheckDecompileDeadline();
        const auto &instruction = LuauInstruction{lpDecoder->DecodeInstruction(function->instructions.at(currentIndex).instruction)};
        const uint8_t opCode = (uint8_t)instruction.GetOpCode();

        {
            if (opCode >= LOP__COUNT)
                throw Fission::DecompilerError("malformed bytecode: opcode is over LOP__COUNT! Cannot lift to Fission IR.");

            const int jumpTarget = Luau::getJumpTarget(instruction.instruction, static_cast<uint32_t>(currentIndex));
            if (jumpTarget != -1 && (jumpTarget < 0 || static_cast<size_t>(jumpTarget) >= function->instructions.size()))
                throw Fission::DecompilerError(
                    "malformed bytecode: instruction would jump too far ahead/back on the instruction stream. This could mean a jump is corrupted and control "
                    "flow "
                    "analysis would fail. Refusing to decompile."
                );
            if (jumpTarget != -1 && auxiliaryWords.contains(static_cast<size_t>(jumpTarget)))
                throw Fission::DecompilerError("malformed bytecode: jump target lands in an auxiliary word");
        }

        switch (opCode) {
        case LOP_NOP:
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP);
            break;
        case LOP_BREAK:
            liftedFunction.instructions.emplace_back(LiftedOperation::BREAK);
            break;
        case LOP_LOADNIL: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::LOAD);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateNil;
            break;
        }
        case LOP_LOADB: {
            const auto jumpOffset = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            auto &instr = liftedFunction.instructions.emplace_back(jumpOffset != 0 ? LiftedOperation::LOADNJUMP : LiftedOperation::LOAD);
            instr.operands.resize(jumpOffset != 0 ? 3 : 2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateBool;
            instr.operands[1].value.imm.b = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            if (jumpOffset != 0) {
                instr.operands[2].type = LiftedOperandType::ImmediateInteger;
                instr.operands[2].value.imm.n = jumpOffset + 1; // LOADB skips C instructions after itself
            }
            break;
        }
        case LOP_LOADN: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::LOAD);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetD();
            break;
        }
        case LOP_LOADKX:
        case LOP_LOADK: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::LOAD);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateConstant;
            if (opCode == LOP_LOADK) {
                instr.operands[1].value.imm.k = instruction.GetD();
            } else {
                instr.operands[1].value.imm.k = ReadAuxWord(function, currentIndex);
            }

            if (instr.operands[1].value.imm.k < 0 || static_cast<size_t>(instr.operands[1].value.imm.k) >= function->constants.size())
                throw Fission::DecompilerError("malformed bytecode: LOADK constant index outside the constant pool");

            RemarkText finalComment{m_remarks};
            auto &k0 = function->constants.at(instr.operands[1].value.imm.k);

            switch (k0.kType) {
            case LUA_TNIL:
                finalComment << "INFO: Loading Constant 'nil'.";
                break;
            case LUA_TBOOLEAN:
                finalComment << "INFO: Loading Constant '" << (std::get<bool>(k0.constantData) ? "true" : "false") << "'.";
                break;
            case LUA_TSTRING:
                finalComment << "INFO: Loading Constant '" << std::get<std::string>(k0.constantData) << "'.";
                break;
            case LUA_TNUMBER:
                finalComment << "INFO: Loading Constant '" << std::get<LuauNumber>(k0.constantData) << "'.";
                break;
            case LUA_TVECTOR: {
                const auto &vec = std::get<LuauVectorConstant>(k0.constantData);
                std::visit(
                    [&](const auto &components) {
                        finalComment << "INFO: Loads Vector3 with components; x = " << components[0] << " y = " << components[1] << " z = " << components[2]
                                     << " w = " << components[3];
                    },
                    vec.components
                );
                break;
            }
            case LUA_TTABLE: {
                finalComment << "INFO: Loads Table Preset.";
                break;
            }
            default: {
                finalComment << "WARNING: Obtaining a non-representable constant which has not been handled. This should never happen unless the bytecode is "
                                "absolutely toasted or the kTable is corrupted";
                break;
            }
            }

            instr.instructionRemarks = finalComment.str();
            // emplace_back can invalidate instruction references.
            if (opCode == LOP_LOADKX)
                liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                    "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_MOVE: {
            if (instruction.GetABCOperand(LuauInstruction::LuauOperand::A) == instruction.GetABCOperand(LuauInstruction::LuauOperand::B)) {
                liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks = "INFO: Copies a register to itself.";
                break;
            }
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::MOVE);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            break;
        }
        case LOP_GETGLOBAL: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::GETGLOBAL);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateConstant;
            instr.operands[1].value.imm.k = ReadAuxWord(function, currentIndex);
            if (instr.operands[1].value.imm.k < 0 || static_cast<size_t>(instr.operands[1].value.imm.k) >= function->constants.size() ||
                !IsGlobalNameConstant(function->constants[instr.operands[1].value.imm.k]))
                throw Fission::DecompilerError(std::format("malformed bytecode: global name K{} is not a valid identifier", instr.operands[1].value.imm.k));

            RemarkText finalComment{m_remarks};
            auto &k0 = function->constants.at(instr.operands[1].value.imm.k);

            if (k0.kType == LUA_TSTRING) {
                finalComment << "INFO: Obtaining Global " << std::get<std::string>(k0.constantData);
            } else {
                finalComment << "WARNING: Obtaining a non-representable global. This should never happen unless the bytecode is absolutely toasted or the "
                                "kTable is corrupted";
            }
            instr.instructionRemarks = finalComment.str();
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_SETGLOBAL: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::SETGLOBAL);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateConstant;
            instr.operands[1].value.imm.k = ReadAuxWord(function, currentIndex);
            if (instr.operands[1].value.imm.k < 0 || static_cast<size_t>(instr.operands[1].value.imm.k) >= function->constants.size() ||
                !IsGlobalNameConstant(function->constants[instr.operands[1].value.imm.k]))
                throw Fission::DecompilerError(std::format("malformed bytecode: global name K{} is not a valid identifier", instr.operands[1].value.imm.k));

            RemarkText finalComment{m_remarks};
            auto &k0 = function->constants.at(instr.operands[1].value.imm.k);

            if (k0.kType == LUA_TSTRING) {
                finalComment << "INFO: Setting Global " << std::get<std::string>(k0.constantData);
            } else {
                finalComment << "WARNING: Setting a non-representable global. This should never happen unless the bytecode is absolutely toasted or the kTable "
                                "is corrupted";
            }

            instr.instructionRemarks = finalComment.str();
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_GETUPVAL: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::GETUPVAL);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            // Reading past the upvalue array is a corrupted operand; the AST lifter would otherwise
            // invent an undefined `uv_N` binding.
            if (instr.operands[1].value.imm.n < 0 || static_cast<uint32_t>(instr.operands[1].value.imm.n) >= function->nups)
                throw Fission::DecompilerError("malformed bytecode: GETUPVAL index outside the upvalue array");

            instr.instructionRemarks =
                Remark("INFO: Loading upvalue at index {} of the function into R{}.", instr.operands[1].value.imm.n, instr.operands[0].value.reg);
            break;
        }
        case LOP_SETUPVAL: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::SETUPVAL);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            if (instr.operands[1].value.imm.n < 0 || static_cast<uint32_t>(instr.operands[1].value.imm.n) >= function->nups)
                throw Fission::DecompilerError("malformed bytecode: SETUPVAL index outside the upvalue array");
            break;
        }
        case LOP_GETIMPORT: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::GETIMPORT);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateConstant; // destination to ktable if loaded properly
            instr.operands[1].value.imm.k = instruction.GetD();
            instr.operands[2].type = LiftedOperandType::ImmediateAux; // index chain
            instr.operands[2].value.imm.u = ReadAuxWord(function, currentIndex);

            // taken from luaV_getimport, thank you Luau, why the fuck isn't this in a fucking macro?
            int id0 = int(instr.operands[2].value.imm.u >> 20) & 1023;
            int id1 = int(instr.operands[2].value.imm.u >> 10) & 1023;
            int id2 = int(instr.operands[2].value.imm.u) & 1023;

            int indexCount = instr.operands[2].value.imm.u >> 30;
            // the compiler's getImportId encodes a path length of 1..3 in the top two bits; luaV_getimport
            // asserts count > 0. a zero count would make the AUX slot disappear from the lifted stream and
            // desynchronise every following instruction index.
            if (indexCount == 0)
                throw Fission::DecompilerError("malformed bytecode: GETIMPORT AUX encodes an empty import path");

            const int importIds[3] = {id0, id1, id2};
            for (int component = 0; component < indexCount; ++component) {
                const int id = importIds[component];
                if (id < 0 || static_cast<size_t>(id) >= function->constants.size() || function->constants[id].kType != LUA_TSTRING ||
                    !Fission::IsValidLuauIdentifier(std::get<std::string>(function->constants[id].constantData)))
                    throw Fission::DecompilerError("malformed bytecode: GETIMPORT path component is not a valid identifier");
            }

            RemarkText finalComment{m_remarks};
            finalComment << "INFO: Index Chain '";
            if (indexCount-- > 0) {
                auto &k0 = function->constants.at(id0);
                if (k0.kType == LUA_TSTRING)
                    finalComment << std::get<std::string>(k0.constantData);
            }
            if (indexCount-- > 0) {
                auto &k1 = function->constants.at(id1);
                if (k1.kType == LUA_TSTRING)
                    finalComment << "." << std::get<std::string>(k1.constantData);
            }
            if (indexCount-- > 0) {
                auto &k2 = function->constants.at(id2);
                if (k2.kType == LUA_TSTRING)
                    finalComment << "." << std::get<std::string>(k2.constantData);
            }

            finalComment << "'";

            instr.instructionRemarks = finalComment.str();
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_GETTABLE: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::GETTABLE);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::Register;
            instr.operands[2].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            instr.instructionRemarks = Remark(
                "INFO: Getting the index (which is present at R{}) of a table at R{} into R{}", instr.operands[2].value.reg, instr.operands[1].value.reg,
                instr.operands[0].value.reg
            );
            break;
        }
        case LOP_SETTABLE: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::SETTABLE);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::Register;
            instr.operands[2].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);

            std::string additionalRemark = "";
            if (instr.operands[0].value.reg == instr.operands[1].value.reg)
                additionalRemark = ". Instruction self references table and value. Potential polymorphic pattern";
            instr.instructionRemarks = Remark(
                "INFO: Setting the index (which is present at R{}) of a table at R{} to R{}{}", instr.operands[2].value.reg, instr.operands[1].value.reg,
                instr.operands[0].value.reg, additionalRemark
            );
            break;
        }
        case LOP_GETUDATAKS:
        case LOP_GETTABLEKS: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::GETTABLEKS);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateConstant;
            instr.operands[2].value.imm.k = NameConstant(function, opCode, ReadAuxWord(function, currentIndex));
            instr.instructionRemarks = Remark(
                "INFO: Getting the index '{}' of a table at R{} into R{}",
                std::get<std::string>(function->constants[instr.operands[2].value.imm.k].constantData), instr.operands[1].value.reg,
                instr.operands[0].value.reg
            );
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_SETUDATAKS:
        case LOP_SETTABLEKS: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::SETTABLEKS);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateConstant;
            instr.operands[2].value.imm.k = NameConstant(function, opCode, ReadAuxWord(function, currentIndex));
            instr.instructionRemarks = Remark(
                "INFO: Setting the index '{}' of a table at R{} to the value in R{}{}",
                std::get<std::string>(function->constants[instr.operands[2].value.imm.k].constantData), instr.operands[1].value.reg,
                instr.operands[0].value.reg,
                instr.operands[0].value.reg == instr.operands[1].value.reg ? ". Instruction self references table and value. Potential polymorphic pattern" : ""
            );
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_GETTABLEN: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::GETTABLEN);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateInteger;
            instr.operands[2].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            instr.instructionRemarks = Remark(
                "INFO: Get the value of the numeric index '{}' of the table present at R{} and save it to R{}", instr.operands[2].value.imm.n + 1,
                instr.operands[1].value.reg, instr.operands[0].value.reg
            );
            break;
        }
        case LOP_SETTABLEN: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::SETTABLEN);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateInteger;
            instr.operands[2].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            instr.instructionRemarks = Remark(
                "INFO: Set the value of the numeric index '{}' of the table present at R{} to the value of R{}", instr.operands[2].value.imm.n + 1,
                instr.operands[1].value.reg, instr.operands[0].value.reg
            );
            break;
        }
        case LOP_NEWCLOSURE: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::NEWCLOSURE);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateConstant;
            instr.operands[1].value.imm.k = instruction.GetD();
            break;
        }
        case LOP_NAMECALLUDATA:
        case LOP_NAMECALL: {
            const auto a = instruction.GetABCOperand(LuauInstruction::LuauOperand::A), b = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            const int32_t name = NameConstant(function, opCode, ReadAuxWord(function, currentIndex));
            const bool callFollows = currentIndex + 2 < function->instructions.size() && [&] {
                const LuauInstruction next{lpDecoder->DecodeInstruction(function->instructions[currentIndex + 2].instruction)};
                return (next.GetOpCode() == LOP_CALL || next.GetOpCode() == LOP_CALLFB) && next.GetABCOperand(LuauInstruction::LuauOperand::A) == a;
            }();
            if (!callFollows) {
                // without its CALL a NAMECALL is only `R(A+1) = obj; R(A) = obj.method`
                auto &self = liftedFunction.instructions.emplace_back(LiftedOperation::MOVE);
                self.operands.resize(2);
                self.operands[0].type = LiftedOperandType::Register;
                self.operands[0].value.reg = a + 1;
                self.operands[1].type = LiftedOperandType::Register;
                self.operands[1].value.reg = b;
                auto &method = liftedFunction.instructions.emplace_back(LiftedOperation::GETTABLEKS);
                method.operands.resize(3);
                method.operands[0].type = LiftedOperandType::Register;
                method.operands[0].value.reg = a;
                method.operands[1].type = LiftedOperandType::Register;
                method.operands[1].value.reg = b;
                method.operands[2].type = LiftedOperandType::ImmediateConstant;
                method.operands[2].value.imm.k = name;
                break;
            }
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::NAMECALL);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = a;
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = b;
            instr.operands[2].type = LiftedOperandType::ImmediateConstant;
            instr.operands[2].value.imm.k = name;

            instr.instructionRemarks = Remark("INFO: Setting up namecall: '{}'", std::get<std::string>(function->constants[name].constantData));
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_CALL: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::CALL);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateInteger;
            instr.operands[2].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);

            bool bIsVarargCall = instr.operands[1].value.imm.n == 0;
            bool bIsVarargReturn = instr.operands[2].value.imm.n == 0;

            std::string argsText;
            if (bIsVarargCall) {
                argsText = std::format("variadic arguments from register {} up to the top of the luau stack", instr.operands[1].value.imm.n);
            } else {
                if (instr.operands[1].value.imm.n - 1 > 1)
                    argsText = std::format(
                        "{} arguments (R{} to R{})", instr.operands[1].value.imm.n - 1, instr.operands[0].value.reg + 1,
                        instr.operands[0].value.reg + (instr.operands[1].value.imm.n - 1) // args are after the function, just like lua_call/lua_pcall in C.
                    );
                else if (instr.operands[1].value.imm.n - 1 == 1) {
                    argsText = std::format(
                        "1 argument (R{})",
                        instr.operands[0].value.reg + 1 // args are after the function, just like lua_call/lua_pcall in C.
                    );
                } else {
                    argsText = "no arguments";
                }
            }

            std::string retsText;
            if (bIsVarargReturn) {
                retsText = "a variadic return";
            } else {
                if (instr.operands[2].value.imm.n - 1 == 0) {
                    retsText = std::format("no arguments as a return");
                } else {
                    if (instr.operands[2].value.imm.n - 1 == 1) {
                        retsText = std::format(
                            "1 argument as a return (R{})", instr.operands[0].value.reg // rets replace the call on stack, like lua call and pcall rets on C.
                        );
                    } else {
                        retsText = std::format(
                            "{} arguments as a return (stored from R{} to R{})", instr.operands[2].value.imm.n - 1, instr.operands[0].value.reg,
                            instr.operands[0].value.reg +
                                (instr.operands[2].value.imm.n - 1) // rets replace the call on stack, like lua call and pcall rets on C.
                        );
                    }
                }
            }

            instr.instructionRemarks = Remark("INFO: Calling function at R{} with {}, expecting {}.", instr.operands[0].value.reg, argsText, retsText);

            break;
        }
        case LOP_RETURN: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::RETURN);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            break;
        }
        case LOP_JUMPX:
        case LOP_JUMPBACK:
        case LOP_JUMP: {
            if ((opCode != LOP_JUMPX && instruction.GetD() == 0) || instruction.GetE() == 0) {
                auto &ins = liftedFunction.instructions.emplace_back(LiftedOperation::NOP);
                ins.instructionRemarks = "WARNING: Op Code simplified, ignored by interpreter (JUMPX/JUMPBACK/JUMP)";
                // kept as the witness of an empty `else` closing a test whose arm is empty too
                ins.operands.resize(1);
                ins.operands[0].type = LiftedOperandType::ImmediateInteger;
                break;
            }

            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::JUMP);
            instr.operands.resize(1);
            instr.operands[0].type = LiftedOperandType::ImmediateInteger;
            if (opCode == LOP_JUMPX) {
                instr.operands[0].value.imm.n = instruction.GetE();
            } else {
                instr.operands[0].value.imm.n = instruction.GetD();
            }
            instr.operands[0].value.imm.n++; // JUMP(X/BACK) instructions needs to jump one further, else we have to compensate at analysis time.
            instr.instructionRemarks = Remark("INFO: Jump PC to {}", currentIndex + instr.operands[0].value.imm.n);

            if (opCode == LOP_JUMPBACK) { // Jump back leaks information that the next instruction following it is actually the beginning of a loop. Jumpback
                                          // signifies the end of the loop. Thanks compiler.
                instr.operands.resize(2);
                instr.operands[1].type = LiftedOperandType::ImmediateBool;
                instr.operands[1].value.imm.b = true;
            }

            break;
        }
        case LOP_JUMPIF:
        case LOP_JUMPIFNOT: {
            if (instruction.GetD() == 0) {
                auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::NOP);
                instr.instructionRemarks = "WARNING: Op Code simplified, ignored by interpreter (JUMPIF/JUMPIFNOT)";
                break;
            }
            auto &instr = liftedFunction.instructions.emplace_back(opCode == LOP_JUMPIF ? LiftedOperation::JUMPIF : LiftedOperation::JUMPIFNOT);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetD();

            break;
        }
        case LOP_JUMPIFEQ:
        case LOP_JUMPIFLE:
        case LOP_JUMPIFLT:
        case LOP_JUMPIFNOTEQ:
        case LOP_JUMPIFNOTLE:
        case LOP_JUMPIFNOTLT: {
            LiftedOperation liftedOpCode;
            switch (opCode) {
            case LOP_JUMPIFEQ:
                liftedOpCode = LiftedOperation::JUMPIFEQ;
                break;
            case LOP_JUMPIFLE:
                liftedOpCode = LiftedOperation::JUMPIFLE;
                break;
            case LOP_JUMPIFLT:
                liftedOpCode = LiftedOperation::JUMPIFLT;
                break;
            case LOP_JUMPIFNOTEQ:
                liftedOpCode = LiftedOperation::JUMPIFNOTEQ;
                break;
            case LOP_JUMPIFNOTLE:
                liftedOpCode = LiftedOperation::JUMPIFNOTLE;
                break;
            case LOP_JUMPIFNOTLT:
                liftedOpCode = LiftedOperation::JUMPIFNOTLT;
                break;

            default:
                ASSERT(false, "how?");
            }

            // D==1 means the branch jumps to the immediately-following instruction; a no-op branch
            // (`if a < b then continue end` at a loop-body end, `if a < b then end`). The branch is dead,
            // but unlike JUMPIF/JUMPIFNOT (a pure truthiness test) these comparison ops STILL evaluate
            // `a <op> b` in the VM, which raises on incompatible types (`"" < f` -> "attempt to compare
            // string < function"). NOPing them dropped that throw. Lift the comparison normally; its two
            // targets resolve to the same next block, and the AST lifter renders `if <cond> then end`
            // (IsTriviallyDeadIf keeps it; only pure-read conditions are dropped), preserving the effect.
            auto &instr = liftedFunction.instructions.emplace_back(liftedOpCode);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetD();
            instr.operands[2].type = LiftedOperandType::Register;
            const uint32_t compared = ReadAuxWord(function, currentIndex);
            if (compared > 0xFF)
                throw Fission::DecompilerError("malformed bytecode: compared register is outside the function's stack space");
            instr.operands[2].value.reg = static_cast<uint8_t>(compared);
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_ADD:
        case LOP_SUB:
        case LOP_MUL:
        case LOP_DIV:
        case LOP_MOD:
        case LOP_POW: {
            LiftedOperation liftedOpCode;
            switch (opCode) {
            case LOP_ADD:
                liftedOpCode = LiftedOperation::ADD;
                break;
            case LOP_SUB:
                liftedOpCode = LiftedOperation::SUB;
                break;
            case LOP_MUL:
                liftedOpCode = LiftedOperation::MUL;
                break;
            case LOP_DIV:
                liftedOpCode = LiftedOperation::DIV;
                break;
            case LOP_MOD:
                liftedOpCode = LiftedOperation::MOD;
                break;
            case LOP_POW:
                liftedOpCode = LiftedOperation::POW;
                break;

            default:
                ASSERT(false, "how?");
            }

            auto &instr = liftedFunction.instructions.emplace_back(liftedOpCode);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::Register;
            instr.operands[2].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            break;
        }
        case LOP_ADDK:
        case LOP_SUBK:
        case LOP_MULK:
        case LOP_DIVK:
        case LOP_MODK:
        case LOP_POWK: {
            LiftedOperation liftedOpCode;
            switch (opCode) {
            case LOP_ADDK:
                liftedOpCode = LiftedOperation::ADDK;
                break;
            case LOP_SUBK:
                liftedOpCode = LiftedOperation::SUBK;
                break;
            case LOP_MULK:
                liftedOpCode = LiftedOperation::MULK;
                break;
            case LOP_DIVK:
                liftedOpCode = LiftedOperation::DIVK;
                break;
            case LOP_MODK:
                liftedOpCode = LiftedOperation::MODK;
                break;
            case LOP_POWK:
                liftedOpCode = LiftedOperation::POWK;
                break;

            default:
                ASSERT(false, "how?");
            }

            auto &instr = liftedFunction.instructions.emplace_back(liftedOpCode);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateConstant;
            instr.operands[2].value.imm.k = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            break;
        }
        case LOP_AND:
        case LOP_OR: {
            auto &instr = liftedFunction.instructions.emplace_back(opCode == LOP_AND ? LiftedOperation::AND : LiftedOperation::OR);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::Register;
            instr.operands[2].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            break;
        }
        case LOP_ANDK:
        case LOP_ORK: {
            auto &instr = liftedFunction.instructions.emplace_back(opCode == LOP_ANDK ? LiftedOperation::ANDK : LiftedOperation::ORK);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateConstant;
            instr.operands[2].value.imm.k = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            break;
        }
        case LOP_CONCAT: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::CONCAT);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::Register;
            instr.operands[2].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            break;
        }
        case LOP_NOT:
        case LOP_MINUS:
        case LOP_LENGTH: {
            LiftedOperation liftedOpCode;
            switch (opCode) {
            case LOP_NOT:
                liftedOpCode = LiftedOperation::NOT;
                break;
            case LOP_MINUS:
                liftedOpCode = LiftedOperation::MINUS;
                break;
            case LOP_LENGTH:
                liftedOpCode = LiftedOperation::LENGTH;
                break;

            default:
                ASSERT(false, "how?");
            }

            auto &instr = liftedFunction.instructions.emplace_back(liftedOpCode);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            break;
        }
        case LOP_NEWTABLE: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::NEWTABLE);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateInteger;
            instr.operands[2].value.imm.n = ReadAuxWord(function, currentIndex);
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_DUPTABLE: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::DUPTABLE);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateConstant;
            instr.operands[1].value.imm.k = instruction.GetD();
            if (instr.operands[1].value.imm.k < 0 || static_cast<size_t>(instr.operands[1].value.imm.k) >= function->constants.size() ||
                function->constants[instr.operands[1].value.imm.k].kType != LUA_TTABLE)
                throw Fission::DecompilerError("malformed bytecode: DUPTABLE template is not a table constant");
            break;
        }
        case LOP_SETLIST: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::SETLIST);
            instr.operands.resize(4);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateInteger;
            instr.operands[2].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            instr.operands[3].type = LiftedOperandType::ImmediateInteger;
            instr.operands[3].value.imm.n = ReadAuxWord(function, currentIndex);
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_FORNPREP: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::FORNPREP);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetD();
            break;
        }
        case LOP_FORNLOOP: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::FORNLOOP);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetD();
            instr.operands[2].type = LiftedOperandType::Register;
            instr.operands[2].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A) + 2; // control variable.
            break;
        }
        case LOP_FORGLOOP: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::FORGLOOP);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetD();
            instr.operands[2].type = LiftedOperandType::ImmediateInteger;
            instr.operands[2].value.imm.n = ReadAuxWord(function, currentIndex);
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_FORGPREP_INEXT: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::FORGPREP_INEXT);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetD();
            break;
        }
        case LOP_FASTCALL3: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::FASTCALL3);
            instr.operands.resize(5);
            instr.operands[0].type = LiftedOperandType::ImmediateInteger;
            instr.operands[0].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateInteger;
            instr.operands[2].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            const auto aux = ReadAuxWord(function, currentIndex);
            instr.operands[3].type = LiftedOperandType::Register;
            instr.operands[3].value.reg = LUAU_INSN_AUX_A(aux);
            instr.operands[4].type = LiftedOperandType::Register;
            instr.operands[4].value.reg = LUAU_INSN_AUX_B(aux);

            instr.instructionRemarks =
                Remark("INFO: Perform FastCall3 of '{}'", GetLuauBuiltinName(static_cast<LuauBuiltinFunction>(instr.operands[0].value.imm.n)));
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_FORGPREP_NEXT: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::FORGPREP_NEXT);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetD();
            break;
        }
        case LOP_GETVARARGS: {
            if (instruction.GetABCOperand(LuauInstruction::LuauOperand::B) == 1) {
                liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks = "INFO: Takes none of the variadic arguments.";
                break;
            }
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::GETVARARGS);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            break;
        }
        case LOP_DUPCLOSURE: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::DUPCLOSURE);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateConstant;
            instr.operands[1].value.imm.k = instruction.GetD();
            if (instr.operands[1].value.imm.k < 0 || static_cast<size_t>(instr.operands[1].value.imm.k) >= function->constants.size() ||
                !std::holds_alternative<LuauProto>(function->constants[instr.operands[1].value.imm.k].constantData))
                throw Fission::DecompilerError("malformed bytecode: DUPCLOSURE constant is not a prototype");
            const auto duplicatedProto = std::get<LuauProto>(function->constants[instr.operands[1].value.imm.k].constantData);
            if (!duplicatedProto)
                throw Fission::DecompilerError("malformed bytecode: DUPCLOSURE constant is not a prototype");
            instr.operands[2].type = LiftedOperandType::ImmediateInteger;
            instr.operands[2].value.imm.n = duplicatedProto->bytecodeId; // Bytecode Identifier

            instr.instructionRemarks = Remark(
                "INFO: Attempt to create a duplicate of the closure at K{} (bytecode id of {}, with name '{}').", instruction.GetD(),
                instr.operands[2].value.imm.n, duplicatedProto->debugName.value_or("anonymous closure")
            );
            break;
        }
        case LOP_PREPVARARGS: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::PREPVARARGS);
            instr.operands.resize(1);
            instr.operands[0].type = LiftedOperandType::ImmediateInteger;
            instr.operands[0].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            break;
        }
        case LOP_FASTCALL: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::FASTCALL);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::ImmediateInteger;
            instr.operands[0].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);

            instr.instructionRemarks =
                Remark("INFO: Perform FastCall of '{}'", GetLuauBuiltinName(static_cast<LuauBuiltinFunction>(instr.operands[0].value.imm.n)));
            break;
        }
        case LOP_FASTPCALL: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::FASTPCALL);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::ImmediateInteger;
            instr.operands[0].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateInteger;
            instr.operands[2].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            instr.instructionRemarks = Remark(
                "INFO: Perform fast protected {} with {} explicit arguments.", instr.operands[0].value.imm.n == 0 ? "pcall" : "xpcall",
                instr.operands[1].value.imm.n
            );
            break;
        }
        case LOP_COVERAGE: {
            auto &ins = liftedFunction.instructions.emplace_back(LiftedOperation::NOP); // Unlikely to be seen in the wild, but we need it
            ins.instructionRemarks = "WARNING: Op Code simplified, ignored by interpreter (COVERAGE)";
            break;
        }
        case LOP_CAPTURE: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::CAPTURE);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::ImmediateInteger;
            instr.operands[0].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            break;
        }
        case LOP_SUBRK:
        case LOP_DIVRK: {
            auto &instr = liftedFunction.instructions.emplace_back(opCode == LOP_SUBRK ? LiftedOperation::SUBRK : LiftedOperation::DIVRK);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateConstant;
            instr.operands[1].value.imm.k = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::Register;
            instr.operands[2].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            break;
        }
        case LOP_FASTCALL1: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::FASTCALL1);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::ImmediateInteger;
            instr.operands[0].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateInteger;
            instr.operands[2].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);

            instr.instructionRemarks =
                Remark("INFO: Perform FastCall1 of '{}'", GetLuauBuiltinName(static_cast<LuauBuiltinFunction>(instr.operands[0].value.imm.n)));
            break;
        }
        case LOP_FASTCALL2: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::FASTCALL2);
            instr.operands.resize(4);
            instr.operands[0].type = LiftedOperandType::ImmediateInteger;
            instr.operands[0].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateInteger;
            instr.operands[2].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            instr.operands[3].type = LiftedOperandType::Register;
            instr.operands[3].value.reg = LUAU_INSN_AUX_A(ReadAuxWord(function, currentIndex));

            instr.instructionRemarks =
                Remark("INFO: Perform FastCall2 of '{}'", GetLuauBuiltinName(static_cast<LuauBuiltinFunction>(instr.operands[0].value.imm.n)));
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_FASTCALL2K: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::FASTCALL2K);
            instr.operands.resize(4);
            instr.operands[0].type = LiftedOperandType::ImmediateInteger;
            instr.operands[0].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateInteger;
            instr.operands[2].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            instr.operands[3].type = LiftedOperandType::ImmediateConstant;
            instr.operands[3].value.imm.k = ReadAuxWord(function, currentIndex);

            instr.instructionRemarks =
                Remark("INFO: Perform FastCall2K of '{}'", GetLuauBuiltinName(static_cast<LuauBuiltinFunction>(instr.operands[0].value.imm.n)));
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_FORGPREP: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::FORGPREP);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetD();
            break;
        }
        case LOP_IDIV: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::IDIV);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::Register;
            instr.operands[2].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            break;
        }
        case LOP_IDIVK: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::IDIVK);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateConstant;
            instr.operands[2].value.imm.k = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            break;
        }
        case LOP_JUMPXEQKNIL:
        case LOP_JUMPXEQKB: {
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::JUMPXEQK);
            instr.operands.resize(4);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetD() + 1;

            const auto aux = ReadAuxWord(function, currentIndex);
            auto constantAsString = std::string("");

            if (opCode == LOP_JUMPXEQKB) {
                instr.operands[2].type = LiftedOperandType::ImmediateBool;
                instr.operands[2].value.imm.b = LUAU_INSN_AUX_KB(aux) != 0;
                constantAsString = std::format("{}", instr.operands[2].value.imm.b);
            } else {
                instr.operands[2].type = LiftedOperandType::ImmediateNil;
                constantAsString = "nil";
            }
            instr.operands[3].type = LiftedOperandType::ImmediateBool; // NOT flag
            instr.operands[3].value.imm.b = LUAU_INSN_AUX_NOT(aux) != 0;

            auto jumpTarget = instr.operands[1].value.imm.n + currentIndex;
            auto targetRegister = instr.operands[0].value.reg;
            auto equal = instr.operands[3].value.imm.b ? " not" : "";

            instr.instructionRemarks =
                Remark("INFO: Jump PC to {} if the value at register {} is{} equal to '{}'.", jumpTarget, targetRegister, equal, constantAsString);
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }

        case LOP_JUMPXEQKN:
        case LOP_JUMPXEQKS: {
            // the VM checks the register's type against the opcode, not the constant's; a mismatched constant never compares equal
            if (const auto aux = ReadAuxWord(function, currentIndex);
                ConstantAt(function, LUAU_INSN_AUX_KV(aux)).kType != (opCode == LOP_JUMPXEQKS ? LUA_TSTRING : LUA_TNUMBER)) {
                if (LUAU_INSN_AUX_NOT(aux) != 0) {
                    auto &jump = liftedFunction.instructions.emplace_back(LiftedOperation::JUMP);
                    jump.operands.resize(1);
                    jump.operands[0].type = LiftedOperandType::ImmediateInteger;
                    jump.operands[0].value.imm.n = instruction.GetD() + 1;
                } else {
                    liftedFunction.instructions.emplace_back(LiftedOperation::NOP);
                }
                liftedFunction.instructions.emplace_back(LiftedOperation::NOP);
                break;
            }
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::JUMPXEQK);
            instr.operands.resize(4);
            instr.operands[0].type = LiftedOperandType::Register; // src
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger; // jmp off
            instr.operands[1].value.imm.n = instruction.GetD() + 1;
            const auto aux = ReadAuxWord(function, currentIndex);
            instr.operands[2].type = LiftedOperandType::ImmediateConstant; // ktable idx
            instr.operands[2].value.imm.k = LUAU_INSN_AUX_KV(aux);
            instr.operands[3].type = LiftedOperandType::ImmediateBool; // NOT flag
            instr.operands[3].value.imm.b = LUAU_INSN_AUX_NOT(aux) != 0;

            auto jumpTarget = instr.operands[1].value.imm.n + currentIndex;
            auto targetRegister = instr.operands[0].value.reg;
            auto equal = instr.operands[3].value.imm.b ? " not" : "";
            auto constantAsString = std::string("");

            auto k0 = function->constants.at(instr.operands[2].value.imm.k);

            switch (k0.kType) {
            case LUA_TSTRING:
                constantAsString = std::format("{}", std::get<std::string>(k0.constantData));
                break;
            case LUA_TNUMBER:
                constantAsString = std::format("{}", std::get<LuauNumber>(k0.constantData));
                break;
            default:;
                constantAsString = "well. This is weird. This instruction is referencing a constant that it shouldn't! Malformed Bytecode!";
                break;
            }

            instr.instructionRemarks = Remark(
                "INFO: Jump PC to {} if the value at register {} is{} equal to the number/string '{}'.", jumpTarget, targetRegister, equal, constantAsString
            );

            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }

        case LOP_CLOSEUPVALS: {
            if (instruction.GetABCOperand(LuauInstruction::LuauOperand::A) > function->maxstacksize)
                throw Fission::DecompilerError("malformed bytecode: CLOSEUPVALS register is outside the frame");
            auto &ins = liftedFunction.instructions.emplace_back(LiftedOperation::NOP);
            ins.instructionRemarks = Remark(
                "WARNING: Op Code simplified, it was previously CLOSEUPVALS, but in decompilation, this doesn't really provide significant information. This "
                "opcode migrates upvalues from the function's uv list to the heap from register R{} downward.",
                instruction.GetABCOperand(LuauInstruction::LuauOperand::A)
            );
            liftedFunction.upvalueCloses.emplace_back(
                static_cast<int32_t>(liftedFunction.instructions.size() - 1), static_cast<uint8_t>(instruction.GetABCOperand(LuauInstruction::LuauOperand::A))
            );
            break;
        }

        case LOP_NEWCLASSMEMBER: {
            // V10. A = class register, C = initial value register (currently always a function), AUX = constant string member name.
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::NEWCLASSMEMBER);
            instr.operands.resize(4);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::Register;
            instr.operands[1].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            instr.operands[2].type = LiftedOperandType::ImmediateConstant;
            instr.operands[2].value.imm.k = NameConstant(function, opCode, ReadAuxWord(function, currentIndex));
            instr.operands[3].type = LiftedOperandType::ImmediateBool;
            instr.operands[3].value.imm.b = instruction.GetABCOperand(LuauInstruction::LuauOperand::B) == LCMV_PRIVATE;
            instr.instructionRemarks = Remark(
                "INFO: Register class member '{}' on class at R{} using value at R{}",
                std::get<std::string>(function->constants[instr.operands[2].value.imm.k].constantData), instr.operands[0].value.reg, instr.operands[1].value.reg
            );
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_NEWCLASS: {
            // V100: A = class, B = superclass or 0xFF, C bit 0 = open, AUX = class shape.
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::NEWCLASS);
            instr.operands.resize(4);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            const auto super = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            if (super == 0xFF) {
                instr.operands[1].type = LiftedOperandType::ImmediateNil;
            } else {
                instr.operands[1].type = LiftedOperandType::Register;
                instr.operands[1].value.reg = super;
            }
            instr.operands[2].type = LiftedOperandType::ImmediateBool;
            instr.operands[2].value.imm.b = (instruction.GetABCOperand(LuauInstruction::LuauOperand::C) & 1u) != 0;
            instr.operands[3].type = LiftedOperandType::ImmediateConstant;
            instr.operands[3].value.imm.k = ReadAuxWord(function, currentIndex);

            const auto &shape = ConstantAt(function, instr.operands[3].value.imm.u);
            if (!shape.IsClassShape())
                throw Fission::DecompilerError("malformed NEWCLASS: AUX is not a class-shape constant");
            instr.instructionRemarks = Remark(
                "INFO: Reify class '{}'{}.", std::get<LuauClassShape>(shape.constantData).className, instr.operands[2].value.imm.b ? " (open)" : ""
            );
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_CONSTRUCT: {
            // V100 class construction: A = target/table register, B = class register, AUX = feedback
            // slot whose value is the constant index of the constructor's table template. Lift it as
            // that table (DUPTABLE), so the following CALL renders as `Class({ ...fields })`.
            const uint32_t slot = ReadAuxWord(function, currentIndex);
            if (slot >= function->constructShapes.size() || function->constructShapes[slot] == InvalidConstructShape ||
                function->constructShapes[slot] >= function->constants.size())
                throw Fission::DecompilerError("malformed CONSTRUCT: feedback slot has no table template");
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::DUPTABLE);
            instr.operands.resize(2);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateConstant;
            instr.operands[1].value.imm.k = static_cast<int32_t>(function->constructShapes[slot]);
            instr.instructionRemarks = "INFO: Allocating class construction table.";
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_FINCONSTRUCT: {
            // V100: finishes the construction started by CONSTRUCT and falls through to the CALL that
            // performs it. It has no source-level effect of its own.
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: Class construction finalized; the following call performs it.";
            break;
        }
        case LOP_GETPRIVATEFIELD:
        case LOP_SETPRIVATEFIELD:
            // NamePrivateMembers rewrites these to named field accesses before lifting; one left here has no class.
            throw Fission::DecompilerError("unsupported opcode: private field access");
        case LOP_CALLFB: {
            // V11. Identical call semantics to LOP_CALL (A = callee register, B = arg count + 1, C = result
            // count + 1); the AUX word carries a runtime feedback slot id that is irrelevant to
            // decompilation. Downstream (CFA/SSA/AST) treats CALLFB exactly like CALL.
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::CALLFB);
            instr.operands.resize(3);
            instr.operands[0].type = LiftedOperandType::Register;
            instr.operands[0].value.reg = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
            instr.operands[1].type = LiftedOperandType::ImmediateInteger;
            instr.operands[1].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::B);
            instr.operands[2].type = LiftedOperandType::ImmediateInteger;
            instr.operands[2].value.imm.n = instruction.GetABCOperand(LuauInstruction::LuauOperand::C);
            instr.instructionRemarks = Remark("INFO: Calling function at R{} (with runtime feedback collection).", instr.operands[0].value.reg);
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_CMPPROTO: {
            // The runtime inliner pastes the body of proto AUX here and jumps to the call it replaced when R(A) holds another
            // closure. That call does what the body does for the proto too, so it alone is lifted.
            auto &instr = liftedFunction.instructions.emplace_back(LiftedOperation::JUMP);
            instr.operands.resize(1);
            instr.operands[0].type = LiftedOperandType::ImmediateInteger;
            instr.operands[0].value.imm.n = instruction.GetD() + 1;
            instr.instructionRemarks = "INFO: runtime-inlined body skipped; the call it stands for follows.";
            // a method's check looks the method up first, and the NAMECALL it jumps to does so again
            const auto &code = function->instructions;
            const auto target = static_cast<int64_t>(currentIndex) + 1 + instruction.GetD();
            if (currentIndex >= 2 && target >= 0 && static_cast<size_t>(target) + 1 < code.size()) {
                auto &lookup = liftedFunction.instructions[currentIndex - 2];
                const LuauInstruction call{lpDecoder->DecodeInstruction(code[target].instruction)};
                const auto method = instruction.GetABCOperand(LuauInstruction::LuauOperand::A);
                if (lookup.operation == LiftedOperation::GETTABLEKS && call.GetOpCode() == LOP_NAMECALL && lookup.operands[0].value.reg == method &&
                    call.GetABCOperand(LuauInstruction::LuauOperand::A) == method &&
                    call.GetABCOperand(LuauInstruction::LuauOperand::B) == lookup.operands[1].value.reg &&
                    code[currentIndex - 1].instruction == code[target + 1].instruction) {
                    lookup.operation = LiftedOperation::NOP;
                    lookup.operands.clear();
                }
            }
            liftedFunction.instructions.emplace_back(LiftedOperation::NOP).instructionRemarks =
                "INFO: padding due to the original instruction requiring an auxiliary.";
            break;
        }
        case LOP_NATIVECALL: {
            auto &ins = liftedFunction.instructions.emplace_back(LiftedOperation::NOP);
            ins.instructionRemarks = "WARNING: Op Code simplified (NATIVECALL). Pseudo-instruction, never emitted by the bytecode compiler.";
            break;
        }

        default:
            if (opCode < LOP_NOP || opCode > LOP__COUNT)
                ASSERT(false, "malformed instruction, potentially mis-sized?", (LuauOpcode)opCode);

            ASSERT(false, "unhandled opcode.", (LuauOpcode)opCode);
            break;
        }

        currentIndex += instruction.GetOpCodeSize();
    }

    // A closure is followed by one CAPTURE per upvalue. The child's declared nups must match them;
    // otherwise the extra upvalues have no cell and later stages index past the captured table.
    for (size_t index = 0; index < liftedFunction.instructions.size(); ++index) {
        const auto &instruction = liftedFunction.instructions[index];
        const DeserializedFunction *child = nullptr;
        if (instruction.operation == LiftedOperation::NEWCLOSURE) {
            const long protoIndex = instruction.operands[1].value.imm.k;
            if (protoIndex < 0 || static_cast<size_t>(protoIndex) >= function->subfunctions.size() || function->subfunctions[protoIndex] == nullptr)
                throw Fission::DecompilerError("malformed bytecode: NEWCLOSURE proto index outside the child prototype table");
            child = function->subfunctions[protoIndex];
        } else if (instruction.operation == LiftedOperation::DUPCLOSURE)
            child = std::get<LuauProto>(function->constants[instruction.operands[1].value.imm.k].constantData);
        else
            continue;
        size_t captures = 0;
        for (size_t next = index + 1; next < liftedFunction.instructions.size(); ++next) {
            const auto operation = liftedFunction.instructions[next].operation;
            if (operation == LiftedOperation::CAPTURE) {
                ++captures;
                continue;
            }
            // Skip the AUX padding the lifter emits for multi-word instructions.
            if (operation == LiftedOperation::NOP)
                continue;
            break;
        }
        if (captures != child->nups)
            throw Fission::DecompilerError("malformed bytecode: closure captures do not match the child prototype's upvalue count");
    }

    // every referenced register must address the stack; a register past maxstacksize (directly or via a
    // call/return count) would index the per-register SSA arrays out of bounds later. drop the sample.
    const long maxReg = function->maxstacksize; // arrays are sized maxstacksize+1
    const auto requireReg = [&](long r) {
        // Index maxstacksize is allocated for SSA replay and the VM tolerates reading the stale slot
        // one past the declared frame, so only indices beyond it are rejected here.
        if (r < 0 || r > maxReg)
            throw Fission::DecompilerError("malformed bytecode: register access outside the function's stack space");
    };
    for (const auto &inst : liftedFunction.instructions) {
        if (inst.operation == LiftedOperation::CAPTURE) {
            // operand[0] = type (0=VAL, 1=REF, 2=UPVAL); only VAL/REF source is a register (UPVAL is an
            // index into the *parent's* upvalue array, not a stack slot).
            const long mode = inst.operands[0].value.imm.n;
            if (mode < 0 || mode > 2)
                throw Fission::DecompilerError("malformed bytecode: CAPTURE has an unknown upvalue mode");
            if (mode != 2)
                requireReg(inst.operands[1].value.reg);
            else if (inst.operands[1].value.reg >= function->nups)
                throw Fission::DecompilerError("malformed bytecode: CAPTURE upvalue index outside the parent's upvalue array");
            continue;
        }
        // ImmediateConstant operands aren't all pool indices (NEWCLOSURE proto, GETIMPORT id); checked at use.
        for (const auto &op : inst.operands)
            if (op.type == LiftedOperandType::Register)
                requireReg(op.value.reg);
        // SETLIST copies a stack range into a fresh table. A range that starts at (or past) the
        // declared frame copies slots the function never owns, including with C == MULTRET where
        // the extent is undefined; that is not a stale read like an oversized CALL window.
        if (inst.operation == LiftedOperation::SETLIST && (inst.operands[0].value.reg >= maxReg || inst.operands[1].value.reg >= maxReg))
            throw Fission::DecompilerError("malformed bytecode: SETLIST range starts outside the function's stack space");
        if (const auto range = SSABuilder::GetImplicitReads(inst); range && range->count > 0)
            requireReg(range->first + range->count - 1);
        SSABuilder::ForEachWrite(inst, requireReg);
    }

    // Validate every lifted jump/branch target against the EXACT offset the control-flow analyzer will
    // use (ControlFlowAnalyzer::GetJumpOffset), which reads the lifted operands rather than the raw
    // instruction. The CFA does `lpTail + offset` and indexes the instruction stream by it; an offset
    // landing outside the stream (corrupt jump displacement) would read out of bounds there. The lifted
    // stream is 1:1 with the raw one, so a target is the instruction's own index plus that offset.
    const long liftedCount = static_cast<long>(liftedFunction.instructions.size());
    // FORNPREP offsets name the FORNLOOP so the latch stands in for the exit. When the compiler threads
    // the exit through the jump after the loop (an enclosing loop's `break`), the skip goes back to the latch, whose own
    // exit takes that jump; threaded anywhere else, the shorthand lands one instruction early, so use the VM target instead.
    boost::unordered_flat_map<long, long> latchOf;
    // a body that opens with a jump the compiler threaded loops back past it: its prep is the last one on the same registers
    std::array<long, 256> lastPrep;
    lastPrep.fill(-1);
    for (long i = 0; i < liftedCount; ++i) {
        const auto &inst = liftedFunction.instructions[i];
        if (inst.operands.size() < 2)
            continue;
        if (inst.operation == LiftedOperation::FORNPREP)
            lastPrep[inst.operands[0].value.reg] = i;
        if (inst.operation != LiftedOperation::FORNLOOP)
            continue;
        const long before = i + inst.operands[1].value.imm.n, prep = lastPrep[inst.operands[0].value.reg];
        latchOf.emplace(prep >= 0 && prep < before && before < i ? prep : before, i);
    }
    const auto runsInto = [&](long from, long to) {
        for (int hops = 0; hops < 16 && from >= 0 && from < liftedCount && from != to; ++hops) {
            const auto &inst = liftedFunction.instructions[from];
            if (inst.operation != LiftedOperation::NOP && (inst.operation != LiftedOperation::JUMP || inst.operands.empty()))
                return false;
            from += inst.operation == LiftedOperation::NOP ? 1 : inst.operands[0].value.imm.n;
        }
        return from == to;
    };
    for (long i = 0; i < liftedCount; ++i) {
        auto &inst = liftedFunction.instructions[i];
        if (inst.operation != LiftedOperation::FORNPREP || inst.operands.size() < 2)
            continue;
        const long target = i + inst.operands[1].value.imm.n;
        if (target < 0 || target >= liftedCount)
            continue;
        if (const auto own = latchOf.find(i); own != latchOf.end() && own->second > i && own->second != target && runsInto(own->second + 1, target + 1)) {
            inst.operands[1].value.imm.n = static_cast<int32_t>(own->second - i);
            continue;
        }
        const auto &latch = liftedFunction.instructions[target];
        if (latch.operation != LiftedOperation::FORNLOOP || latch.operands.empty() || latch.operands[0].value.reg != inst.operands[0].value.reg)
            ++inst.operands[1].value.imm.n;
    }
    for (long i = 0; i < liftedCount; ++i) {
        const auto &inst = liftedFunction.instructions[i];
        const auto &ops = inst.operands;
        long offset = 0;
        bool isJump = true;
        switch (inst.operation) {
        case LiftedOperation::JUMP:
            offset = ops.size() > 0 ? ops[0].value.imm.n : 0;
            break;
        case LiftedOperation::LOADNJUMP:
            offset = ops.size() > 2 ? ops[2].value.imm.n : 0;
            break;
        case LiftedOperation::FORNPREP:
        case LiftedOperation::FORNLOOP:
        case LiftedOperation::FORGLOOP:
        case LiftedOperation::JUMPXEQK:
        case LiftedOperation::CMPPROTO:
            offset = ops.size() > 1 ? ops[1].value.imm.n : 0;
            break;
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
            offset = ops.size() > 1 ? ops[1].value.imm.n + 1 : 0;
            break;
        default:
            isJump = false;
            break;
        }
        if (isJump) {
            const long target = i + offset;
            if (target < 0 || target >= liftedCount)
                throw Fission::DecompilerError("malformed bytecode: jump target outside the instruction stream");
        }
    }

    ReturnBehindProducers(liftedFunction.instructions);

    // every raw slot (including AUX words) must have exactly one lifted slot; downstream stages map
    // instructionIndex back into the raw stream and assume this 1:1 correspondence.
    if (liftedFunction.instructions.size() != function->instructions.size())
        throw Fission::DecompilerError("malformed bytecode: lifted instruction count does not match the raw instruction stream");

    for (size_t currentIndex = 0; currentIndex < function->instructions.size(); currentIndex++) {
        liftedFunction.instructions.at(currentIndex).instructionIndex = (int32_t)currentIndex;
    }

    MarkWrittenReturns(function, liftedFunction.instructions);
    DemoteFrozenReferenceCaptures(function, liftedFunction);
    return liftedFunction;
}

bool BytecodeLifter::ChildWritesUpvalue(const DeserializedFunction *child, uint32_t upvalue, int depth) const {
    if (!child || depth > 16)
        return true;
    const DeserializedFunction *capturing = nullptr;
    uint32_t captureIndex = 0;
    for (size_t pc = 0; pc < child->instructions.size();) {
        const LuauInstruction raw{lpDecoder->DecodeInstruction(child->instructions[pc].instruction)};
        const auto op = static_cast<LuauOpcode>(raw.GetOpCode());
        if (op == LOP_SETUPVAL && raw.GetABCOperand(LuauInstruction::LuauOperand::B) == upvalue)
            return true;
        if (op == LOP_NEWCLOSURE || op == LOP_DUPCLOSURE) {
            const auto d = raw.GetD();
            capturing = nullptr;
            captureIndex = 0;
            if (op == LOP_NEWCLOSURE && d >= 0 && static_cast<size_t>(d) < child->subfunctions.size())
                capturing = child->subfunctions[d];
            else if (op == LOP_DUPCLOSURE && d >= 0 && static_cast<size_t>(d) < child->constants.size() &&
                     std::holds_alternative<LuauProto>(child->constants[d].constantData))
                capturing = std::get<LuauProto>(child->constants[d].constantData);
        } else if (op == LOP_CAPTURE) {
            if (raw.GetABCOperand(LuauInstruction::LuauOperand::A) == LCT_UPVAL && raw.GetABCOperand(LuauInstruction::LuauOperand::B) == upvalue &&
                ChildWritesUpvalue(capturing, captureIndex, depth + 1))
                return true;
            ++captureIndex;
        }
        pc += std::max<size_t>(raw.GetOpCodeSize(), 1);
    }
    return false;
}

// a cell only its constant declaration writes, and no closure writes through, holds that constant whenever it is captured
void BytecodeLifter::DemoteFrozenReferenceCaptures(const DeserializedFunction *function, LiftedFunction &lifted) const {
    auto &instructions = lifted.instructions;
    std::bitset<256> referenced;
    for (const auto &instruction : instructions)
        if (instruction.operation == LiftedOperation::CAPTURE && instruction.operands.size() > 1 && instruction.operands[0].value.imm.n == LCT_REF)
            referenced.set(instruction.operands[1].value.reg);
    if (referenced.none())
        return;

    std::array<int, 256> writes{};
    std::bitset<256> constantWrite;
    for (const auto &instruction : instructions) {
        const bool constant = instruction.operation == LiftedOperation::LOAD && instruction.operands.size() > 1;
        const auto count = [&](int reg) {
            if (reg < 256 && referenced.test(reg)) {
                ++writes[reg];
                constantWrite.set(reg, constant);
            }
        };
        SSABuilder::ForEachWrite(instruction, count);
        if (SSABuilder::IsMultret(instruction))
            for (int reg = instruction.operands[0].value.reg + 1; reg < 256; ++reg)
                count(reg);
    }

    std::bitset<256> frozen;
    for (size_t reg = function->numparams; reg < 256; ++reg)
        frozen.set(reg, referenced.test(reg) && writes[reg] == 1 && constantWrite.test(reg));
    const DeserializedFunction *capturing = nullptr;
    uint32_t captureIndex = 0;
    for (const auto &instruction : instructions) {
        if (instruction.operation == LiftedOperation::NEWCLOSURE || instruction.operation == LiftedOperation::DUPCLOSURE) {
            const long k = instruction.operands.size() > 1 ? instruction.operands[1].value.imm.k : -1;
            capturing = instruction.operation == LiftedOperation::NEWCLOSURE && k >= 0 && static_cast<size_t>(k) < function->subfunctions.size()
                            ? function->subfunctions[k]
                            : nullptr;
            captureIndex = 0;
        } else if (instruction.operation == LiftedOperation::CAPTURE && instruction.operands.size() > 1) {
            if (instruction.operands[0].value.imm.n == LCT_REF && frozen.test(instruction.operands[1].value.reg) &&
                ChildWritesUpvalue(capturing, captureIndex, 0))
                frozen.reset(instruction.operands[1].value.reg);
            ++captureIndex;
        }
    }
    for (auto &instruction : instructions)
        if (instruction.operation == LiftedOperation::CAPTURE && instruction.operands.size() > 1 && instruction.operands[0].value.imm.n == LCT_REF &&
            frozen.test(instruction.operands[1].value.reg)) {
            instruction.operands.resize(3);
            instruction.operands[2].type = LiftedOperandType::ImmediateBool;
            instruction.operands[2].value.imm.b = true;
        }
}

// every closure of a proto that captures a frozen cell, or an upvalue already known frozen, holds the cell's constant there;
// a proto closed over at several sites knows an upvalue only when all of them agree
static void PropagateFrozenUpvalues(LiftedFunction &root) {
    std::unordered_map<const DeserializedFunction *, LiftedFunction *> byProto;
    std::vector<LiftedFunction *> order;
    for (std::vector<LiftedFunction *> pending{&root}; !pending.empty();) {
        auto *function = pending.back();
        pending.pop_back();
        order.push_back(function);
        byProto.emplace(function->lpDeserialized, function);
        for (auto &sub : function->subfunctions)
            pending.push_back(&sub);
    }
    const auto constantOf = [](const LiftedFunction &function, const LiftedOperand &operand) -> std::optional<FrozenConstant> {
        switch (operand.type) {
        case LiftedOperandType::ImmediateNil:
            return FrozenConstant{std::monostate{}};
        case LiftedOperandType::ImmediateBool:
            return FrozenConstant{operand.value.imm.b};
        case LiftedOperandType::ImmediateInteger:
            return FrozenConstant{static_cast<double>(operand.value.imm.n)};
        case LiftedOperandType::ImmediateConstant: {
            const auto &constants = function.lpDeserialized->constants;
            if (operand.value.imm.k < 0 || static_cast<size_t>(operand.value.imm.k) >= constants.size())
                return std::nullopt;
            const auto &data = constants[operand.value.imm.k].constantData;
            if (const auto *number = std::get_if<LuauNumber>(&data))
                return FrozenConstant{static_cast<double>(*number)};
            if (const auto *text = std::get_if<LuauString>(&data))
                return FrozenConstant{*text};
            return std::nullopt;
        }
        default:
            return std::nullopt;
        }
    };
    const auto same = [](const std::optional<FrozenConstant> &lhs, const std::optional<FrozenConstant> &rhs) {
        if (!lhs || !rhs || lhs->index() != rhs->index())
            return !lhs && !rhs;
        const auto *left = std::get_if<double>(&*lhs), *right = std::get_if<double>(&*rhs);
        return left && right ? Fission::SameNumber(*left, *right) : *lhs == *rhs;
    };
    for (bool changed = true; changed;) {
        Fission::CheckDecompileDeadline();
        changed = false;
        // per proto and upvalue: unset until a site is seen, then the value all sites agree on
        std::unordered_map<const DeserializedFunction *, std::vector<std::optional<std::optional<FrozenConstant>>>> seen;
        for (auto *function : order) {
            std::array<const LiftedOperand *, 256> loads{};
            for (const auto &instruction : function->instructions)
                if (instruction.operation == LiftedOperation::LOAD && instruction.operands.size() > 1 &&
                    instruction.operands[0].type == LiftedOperandType::Register)
                    loads[instruction.operands[0].value.reg] = &instruction.operands[1];
            const auto *deserialized = function->lpDeserialized;
            const DeserializedFunction *capturing = nullptr;
            size_t captureIndex = 0;
            for (const auto &instruction : function->instructions) {
                const auto &ops = instruction.operands;
                if (instruction.operation == LiftedOperation::NEWCLOSURE || instruction.operation == LiftedOperation::DUPCLOSURE) {
                    const long k = ops.size() > 1 ? ops[1].value.imm.k : -1;
                    capturing = nullptr;
                    if (instruction.operation == LiftedOperation::NEWCLOSURE && k >= 0 && static_cast<size_t>(k) < deserialized->subfunctions.size())
                        capturing = deserialized->subfunctions[k];
                    else if (instruction.operation == LiftedOperation::DUPCLOSURE && k >= 0 && static_cast<size_t>(k) < deserialized->constants.size() &&
                             std::holds_alternative<LuauProto>(deserialized->constants[k].constantData))
                        capturing = std::get<LuauProto>(deserialized->constants[k].constantData);
                    captureIndex = 0;
                    continue;
                }
                if (instruction.operation != LiftedOperation::CAPTURE || ops.size() < 2 || !capturing)
                    continue;
                std::optional<FrozenConstant> value;
                const uint8_t source = ops[1].value.reg;
                if (EffectiveCaptureMode(instruction) == LCT_VAL && ops[0].value.imm.n == LCT_REF && loads[source])
                    value = constantOf(*function, *loads[source]);
                else if (ops[0].value.imm.n == LCT_UPVAL && source < function->frozenUpvalues.size())
                    value = function->frozenUpvalues[source];
                auto &slots = seen[capturing];
                if (slots.size() <= captureIndex)
                    slots.resize(captureIndex + 1);
                if (auto &slot = slots[captureIndex]; !slot)
                    slot = value;
                else if (!same(*slot, value))
                    *slot = std::nullopt;
                ++captureIndex;
            }
        }
        for (auto &[proto, slots] : seen) {
            const auto found = byProto.find(proto);
            if (found == byProto.end())
                continue;
            std::vector<std::optional<FrozenConstant>> known(slots.size());
            for (size_t index = 0; index < slots.size(); ++index)
                if (slots[index])
                    known[index] = *slots[index];
            auto &current = found->second->frozenUpvalues;
            if (current.size() != known.size() || !std::ranges::equal(current, known, same)) {
                current = std::move(known);
                changed = true;
            }
        }
    }
}

LiftedFunction BytecodeLifter::LiftDeserializedBytecode(const DeserializedBytecode &bytecode, bool apart) {
    struct Frame {
        LiftedFunction lifted;
        // Child protos this frame still has to lift.
        std::vector<const DeserializedFunction *> children;
        size_t nextChild;
    };
    std::vector<Frame> stack;
    std::unordered_set<const DeserializedFunction *> onPath;
    // Every proto is lifted once: the O2 inliner copies code, so one proto can have several parents and the subfunction graph is a DAG,
    // and a reference resolves by bytecode id to the copy the parent that reaches it first has (see ASTLifter). Lifted `apart`, each
    // parent gets its own until the copies double the program, for they multiply exponentially on that DAG.
    std::unordered_set<const DeserializedFunction *> lifted;
    size_t spare = 0;
    for (const auto &function : bytecode.functions)
        spare += function.instructions.size();
    const auto takesCopy = [&](const DeserializedFunction *child) {
        if (!lifted.contains(child))
            return true;
        const size_t size = child->instructions.size();
        if (!apart || onPath.contains(child) || size > spare)
            return false;
        spare -= size;
        return true;
    };
    const auto push = [&](const DeserializedFunction *function, bool bIsMain) {
        if (!onPath.insert(function).second)
            throw Fission::DecompilerError("malformed bytecode: function references itself (cycle). Cowardly refusing to decompile!");
        lifted.insert(function);
        std::vector<const DeserializedFunction *> children;
        children.reserve(function->subfunctions.size());
        std::unordered_set<const DeserializedFunction *> queued;
        for (const auto *child : function->subfunctions)
            if (child != nullptr && queued.insert(child).second && takesCopy(child))
                children.push_back(child);
        stack.push_back({LiftFunctionBytecodeInternal(function, bIsMain), std::move(children), 0});
    };

    push(bytecode.lpMainFunction, true);
    for (;;) {
        Fission::CheckDecompileDeadline();
        auto &top = stack.back();
        if (top.nextChild < top.children.size()) {
            push(top.children[top.nextChild++], false);
            continue;
        }
        LiftedFunction done = std::move(top.lifted);
        onPath.erase(done.lpDeserialized);
        stack.pop_back();
        if (stack.empty()) {
            PropagateFrozenUpvalues(done);
            return done;
        }
        stack.back().lifted.subfunctions.push_back(std::move(done));
    }
}

std::string_view OperationToString(LiftedOperation operation) {
    switch (operation) {
    case LiftedOperation::NOP:
        return "NOP";
    case LiftedOperation::BREAK:
        return "DEBUGBREAK";
    case LiftedOperation::LOAD:
        return "LOAD";
    case LiftedOperation::LOADNJUMP:
        return "LOAD_AND_JUMP";
    case LiftedOperation::MOVE:
        return "MOVE";
    case LiftedOperation::GETGLOBAL:
        return "GETGLOBAL";
    case LiftedOperation::SETGLOBAL:
        return "SETGLOBAL";
    case LiftedOperation::GETUPVAL:
        return "GETUPVAL";
    case LiftedOperation::SETUPVAL:
        return "SETUPVAL";
    case LiftedOperation::GETIMPORT:
        return "GETIMPORT";
    case LiftedOperation::GETTABLE:
        return "GETTABLE";
    case LiftedOperation::SETTABLE:
        return "SETTABLE";
    case LiftedOperation::GETTABLEKS:
        return "GETTABLEKS";
    case LiftedOperation::SETTABLEKS:
        return "SETTABLEKS";
    case LiftedOperation::GETTABLEN:
        return "GETTABLEN";
    case LiftedOperation::SETTABLEN:
        return "SETTABLEN";
    case LiftedOperation::NEWTABLE:
        return "NEWTABLE";
    case LiftedOperation::DUPTABLE:
        return "DUPTABLE";
    case LiftedOperation::SETLIST:
        return "SETLIST";
    case LiftedOperation::NEWCLOSURE:
        return "NEWCLOSURE";
    case LiftedOperation::DUPCLOSURE:
        return "DUPCLOSURE";
    case LiftedOperation::NAMECALL:
        return "NAMECALL";
    case LiftedOperation::CALL:
        return "CALL";
    case LiftedOperation::RETURN:
        return "RETURN";
    case LiftedOperation::GETVARARGS:
        return "GETVARARGS";
    case LiftedOperation::PREPVARARGS:
        return "PREPVARARGS";
    case LiftedOperation::CAPTURE:
        return "CAPTURE";
    case LiftedOperation::FASTCALL:
        return "FASTCALL";
    case LiftedOperation::FASTPCALL:
        return "FASTPCALL";
    case LiftedOperation::FASTCALL1:
        return "FASTCALL1";
    case LiftedOperation::FASTCALL2:
        return "FASTCALL2";
    case LiftedOperation::FASTCALL2K:
        return "FASTCALL2K";
    case LiftedOperation::FASTCALL3:
        return "FASTCALL3";
    case LiftedOperation::JUMP:
        return "JUMP";
    case LiftedOperation::JUMPIF:
        return "JUMPIF";
    case LiftedOperation::JUMPIFNOT:
        return "JUMPIFNOT";
    case LiftedOperation::JUMPIFEQ:
        return "JUMPIFEQ";
    case LiftedOperation::JUMPIFLE:
        return "JUMPIFLE";
    case LiftedOperation::JUMPIFLT:
        return "JUMPIFLT";
    case LiftedOperation::JUMPIFNOTEQ:
        return "JUMPIFNOTEQ";
    case LiftedOperation::JUMPIFNOTLE:
        return "JUMPIFNOTLE";
    case LiftedOperation::JUMPIFNOTLT:
        return "JUMPIFNOTLT";
    case LiftedOperation::FORNPREP:
        return "FORNPREP";
    case LiftedOperation::FORNLOOP:
        return "FORNLOOP";
    case LiftedOperation::FORGLOOP:
        return "FORGLOOP";
    case LiftedOperation::FORGPREP:
        return "FORGPREP";
    case LiftedOperation::FORGPREP_INEXT:
        return "FORGPREP_INEXT";
    case LiftedOperation::FORGPREP_NEXT:
        return "FORGPREP_NEXT";
    case LiftedOperation::ADD:
        return "ADD";
    case LiftedOperation::SUB:
        return "SUB";
    case LiftedOperation::MUL:
        return "MUL";
    case LiftedOperation::DIV:
        return "DIV";
    case LiftedOperation::IDIV:
        return "IDIV";
    case LiftedOperation::MOD:
        return "MOD";
    case LiftedOperation::POW:
        return "POW";
    case LiftedOperation::ADDK:
        return "ADDK";
    case LiftedOperation::SUBK:
        return "SUBK";
    case LiftedOperation::MULK:
        return "MULK";
    case LiftedOperation::DIVK:
        return "DIVK";
    case LiftedOperation::IDIVK:
        return "IDIVK";
    case LiftedOperation::MODK:
        return "MODK";
    case LiftedOperation::POWK:
        return "POWK";
    case LiftedOperation::SUBRK:
        return "SUBRK";
    case LiftedOperation::DIVRK:
        return "DIVRK";
    case LiftedOperation::AND:
        return "AND";
    case LiftedOperation::OR:
        return "OR";
    case LiftedOperation::ANDK:
        return "ANDK";
    case LiftedOperation::ORK:
        return "ORK";
    case LiftedOperation::CONCAT:
        return "CONCAT";
    case LiftedOperation::NOT:
        return "NOT";
    case LiftedOperation::MINUS:
        return "MINUS";
    case LiftedOperation::LENGTH:
        return "LENGTH";
    case LiftedOperation::JUMPXEQK:
        return "JMPXIFKEQ";
    case LiftedOperation::GETUDATAKS:
        return "GETUDATAKS";
    case LiftedOperation::SETUDATAKS:
        return "SETUDATAKS";
    case LiftedOperation::NAMECALLUDATA:
        return "NAMECALLUDATA";
    case LiftedOperation::NEWCLASSMEMBER:
        return "NEWCLASSMEMBER";
    case LiftedOperation::CALLFB:
        return "CALLFB";
    case LiftedOperation::CMPPROTO:
        return "CMPPROTO";
    case LiftedOperation::NEWCLASS:
        return "NEWCLASS";
    case LiftedOperation::CONDVALUE:
        return "CONDVALUE";
    case LiftedOperation::PHI:
        return "PHI";
    default:
        ASSERT(false, "unhandled operation. No string representation available, so we panic.");
        return "UNKNOWN";
    }
}
