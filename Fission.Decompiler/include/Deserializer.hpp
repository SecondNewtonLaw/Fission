#pragma once
#include <cstdint>
#include <string>
#include <string_view>

#include "BinaryReader.hpp"
#include "Luau/Bytecode.h"
#include "Luau/BytecodeUtils.h"
#include "lua.h"
#include <array>
#include <cctype>
#include <cstring>
#include <libassert/assert.hpp>
#include <memory>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <variant>
#include <vector>

#define USERDATA_TYPE_LIMIT (LBC_TYPE_TAGGED_USERDATA_END - LBC_TYPE_TAGGED_USERDATA_BASE)

using LuauUserdataTypeNames = std::array<std::string, USERDATA_TYPE_LIMIT>;

struct DeserializedBytecode;
struct LuauLocalVar {
    std::string varname;
    int startpc;
    int endpc;
    uint8_t reg;
};

typedef uint32_t Instruction;
inline constexpr uint32_t InvalidConstructShape = 0xFFFFFFFFu;
struct DeserializedFunction;

struct LuauInstruction {
    Instruction instruction;

    LuauInstruction() : instruction(0) {}

    LuauInstruction(const Instruction instruction) { this->instruction = instruction; }

    [[nodiscard]] int GetOpCodeSize() const { return Luau::getOpLength(this->GetOpCode()); }

    [[nodiscard]] LuauOpcode GetOpCode() const { return static_cast<LuauOpcode>(LUAU_INSN_OP(this->instruction)); }

    enum class LuauOperand : uint8_t { A, B, C, D, E };

    [[nodiscard]] uint8_t GetABCOperand(const LuauOperand operand) const {
        ASSERT(operand <= LuauOperand::C && operand >= LuauOperand::A, "malformed request for an ABC operand.");

        switch (operand) {
        case LuauOperand::A:
            return LUAU_INSN_A(instruction);
        case LuauOperand::B:
            return LUAU_INSN_B(instruction);
        case LuauOperand::C:
            return LUAU_INSN_C(instruction);

        default:
            ASSERT(false, "malformed request for an ABC operand, operand out of range.");
        }

        UNREACHABLE();
    }

    [[nodiscard]] int16_t GetD() const { return LUAU_INSN_D(instruction); }

    [[nodiscard]] int32_t GetE() const { return LUAU_INSN_E(instruction); }
};

typedef double LuauNumber;
typedef std::string LuauString;
typedef bool LuauBoolean;
typedef DeserializedFunction *LuauProto; // bytecode id?

struct LuauVectorConstant {
    using Float = std::array<float, 4>;
    using Double = std::array<double, 4>;

    std::variant<Float, Double> components;

    LuauVectorConstant(float x, float y, float z, float w) : components(Float{x, y, z, w}) {}
    LuauVectorConstant(double x, double y, double z, double w) : components(Double{x, y, z, w}) {}
};

struct LuauTable {
    std::vector<std::string> keys{};
    std::vector<int32_t> valueConstantIndices{};
    // set where a key is not a string; `keys` then holds "" at that position
    std::vector<int32_t> nonStringKeyConstants{};
};

// V10 class shape names a class and its declared members; NEWCLASSMEMBER provides method values.
struct LuauClassShape {
    std::string className{};
    std::vector<std::string> propertyNames{};
    std::vector<std::string> methodNames{};
    // Private members are anonymous in the bytecode: they occupy slots but have no name ids.
    uint8_t numPrivateInstanceProps = 0;
    uint8_t numPrivateStaticProps = 0;
    // names the decompiler gives the private instance slots, in slot order
    std::vector<std::string> privatePropertyNames{};
};

struct LuauConstant {
    lua_Type kType{};
    std::variant<LuauTable, LuauString, LuauVectorConstant, LuauNumber, LuauBoolean, LuauProto, LuauClassShape> constantData{};

    LuauConstant() : kType(LUA_TNIL) {}

    LuauConstant(const lua_Type kType) { this->kType = kType; }

    // Class shapes use LUA_TNIL because they have no runtime Lua type.
    [[nodiscard]] bool IsClassShape() const { return std::holds_alternative<LuauClassShape>(constantData); }

    template <typename T> T GetValue() const {
        static_assert(
            typeid(T) == typeid(LuauTable) || typeid(T) == typeid(LuauString) || typeid(T) == typeid(LuauVectorConstant) || typeid(T) == typeid(LuauNumber) ||
                typeid(T) == typeid(LuauBoolean) || typeid(T) == typeid(LuauProto),
            "invalid templated typename T!"
        );
        return std::get<T>(constantData);
    }
};

struct DeserializedFunction {
    std::uint8_t uTypeVersion;
    std::uint8_t uBytecodeVersion;

    std::uint32_t bytecodeId{};
    std::uint8_t maxstacksize{};
    std::uint8_t numparams{};
    std::uint8_t nups{};
    bool isvararg{};
    bool bIsMain{};
    std::uint8_t flags{};

    std::vector<uint8_t> typeinfo{};
    // Byte offset of the instruction array in the source file. Consumers that map the raw bytecode
    // (debuggers, Binary Ninja views) place the proto's code at this offset.
    std::size_t instructionOffset = 0;
    std::vector<LuauInstruction> instructions{};
    std::vector<LuauConstant> constants{};
    // Feedback slot -> constant index of the CONSTRUCT table template (v11+, class bytecode).
    std::vector<uint32_t> constructShapes{};
    std::vector<DeserializedFunction *> subfunctions{};
    std::uint32_t lineDefined;
    std::optional<std::string> debugName;
    std::uint8_t linegaplog2;
    std::vector<std::uint8_t> lineinfo;
    // Offset avoids a pointer that would dangle when the enclosing function moves.
    std::size_t abslineinfoOffset = 0;
    // where code put in later moved each word; empty while the code is as compiled
    std::vector<std::int32_t> codeMovedTo{};
    std::vector<LuauLocalVar> locvars{};
    std::vector<std::string> upvalueNames;
    std::shared_ptr<const LuauUserdataTypeNames> userdataTypeNames;

    // the source line of an instruction, where line info was kept
    std::optional<int32_t> LineAt(int32_t pc) const {
        if (pc < 0 || static_cast<size_t>(pc) >= abslineinfoOffset)
            return std::nullopt;
        const size_t offset = abslineinfoOffset + (static_cast<size_t>(pc) >> linegaplog2) * sizeof(int);
        if (offset + sizeof(int) > lineinfo.size())
            return std::nullopt;
        int base = 0;
        std::memcpy(&base, lineinfo.data() + offset, sizeof(int));
        return base + lineinfo[static_cast<size_t>(pc)];
    }
};

struct DeserializedBytecode {
    std::uint8_t bytecodeVersion = 0;
    std::uint8_t typesVersion = 0;
    std::vector<std::string> stringTable{};
    // Byte offset of each string's payload (after its length varint) in the source file.
    std::vector<std::size_t> stringTableOffsets{};
    std::vector<DeserializedFunction> functions{};
    std::array<uint32_t, USERDATA_TYPE_LIMIT> userdataMappings{};
    DeserializedFunction *lpMainFunction;

    std::optional<std::string> ReadFromStringTable(const std::uint32_t stringId) const {
        if (stringId == 0)
            return std::nullopt;

        // Malformed string references return an empty optional.
        if (stringId - 1 >= stringTable.size())
            return std::nullopt;

        return stringTable[stringId - 1];
    }
};

class Deserializer {

  public:
    static bool IsValidTypeName(std::string_view name) {
        bool segmentStart = true;
        for (const unsigned char c : name) {
            if (c == '.') {
                if (segmentStart)
                    return false;
                segmentStart = true;
            } else if ((segmentStart && (std::isalpha(c) || c == '_')) || (!segmentStart && (std::isalnum(c) || c == '_'))) {
                segmentStart = false;
            } else {
                return false;
            }
        }
        return !segmentStart;
    }

    static std::string GetBytecodeTypeName(uint8_t typeByte, const LuauUserdataTypeNames *userdataTypeNames = nullptr) {
        uint8_t baseType = typeByte & ~LBC_TYPE_OPTIONAL_BIT;
        bool isOptional = (typeByte & LBC_TYPE_OPTIONAL_BIT) != 0;

        std::string typeName;

        if (baseType >= LBC_TYPE_TAGGED_USERDATA_BASE && baseType < LBC_TYPE_TAGGED_USERDATA_END) {
            const auto index = static_cast<size_t>(baseType - LBC_TYPE_TAGGED_USERDATA_BASE);
            if (userdataTypeNames && IsValidTypeName((*userdataTypeNames)[index]))
                typeName = (*userdataTypeNames)[index];
            else
                typeName = "any --[[ userdata, unmapped ]]";
        } else {
            switch (baseType) {
            case LBC_TYPE_NIL:
                typeName = "nil";
                break;
            case LBC_TYPE_BOOLEAN:
                typeName = "boolean";
                break;
            case LBC_TYPE_NUMBER:
                typeName = "number";
                break;
            case LBC_TYPE_STRING:
                typeName = "string";
                break;
            case LBC_TYPE_TABLE:
                typeName = "{ [any]: any }";
                break;
            case LBC_TYPE_FUNCTION:
                typeName = "(...any) -> ...any";
                break;
            case LBC_TYPE_THREAD:
                typeName = "thread";
                break;
            case LBC_TYPE_USERDATA:
                typeName = "userdata";
                break;
            case LBC_TYPE_VECTOR:
                typeName = "vector";
                break;
            case LBC_TYPE_BUFFER:
                typeName = "buffer";
                break;
            case LBC_TYPE_ANY:
                typeName = "any";
                break;
            default:
                typeName = "unknown";
                break;
            }
        }

        if (isOptional) {
            typeName = (baseType == LBC_TYPE_FUNCTION ? "(" + typeName + ")?" : typeName + "?");
        }

        return typeName;
    }

    static std::optional<std::string> TryGetTypeName(DeserializedFunction *lpFunc, uint8_t arg) {
        if (lpFunc == nullptr || lpFunc->typeinfo.empty())
            return std::nullopt;

        BinaryReader reader{lpFunc->typeinfo.data(), lpFunc->typeinfo.size()};

        auto typeSize = reader.ReadVariableInteger32();
        reader.ReadVariableInteger32();
        reader.ReadVariableInteger32();

        if (typeSize == 0 || typeSize < 2 + static_cast<uint32_t>(arg) + 1)
            return std::nullopt;

        if (static_cast<size_t>(reader.GetEndPosition() - reader.GetCurrentReaderPosition()) < typeSize)
            return std::nullopt;

        auto types = reader.GetCurrentReaderPosition();
        const auto typeByte = types[2 + arg];
        const auto baseType = typeByte & ~LBC_TYPE_OPTIONAL_BIT;
        if (baseType >= LBC_TYPE_TAGGED_USERDATA_BASE && baseType < LBC_TYPE_TAGGED_USERDATA_END &&
            (!lpFunc->userdataTypeNames || !IsValidTypeName((*lpFunc->userdataTypeNames)[baseType - LBC_TYPE_TAGGED_USERDATA_BASE])))
            return std::nullopt;
        return GetBytecodeTypeName(typeByte, lpFunc->userdataTypeNames.get());
    }

    struct TypedLocal {
        uint8_t reg;
        uint32_t startpc;
        uint32_t endpc;
        std::string typeName;
    };

    // Locals the compiler annotated with a concrete type; untyped (`any`) entries are skipped.
    static std::vector<TypedLocal> GetTypedLocals(DeserializedFunction *lpFunc) {
        std::vector<TypedLocal> result{};
        if (lpFunc == nullptr || lpFunc->typeinfo.empty())
            return result;

        BinaryReader reader{lpFunc->typeinfo.data(), lpFunc->typeinfo.size()};
        const auto typeSize = reader.ReadVariableInteger32();
        const auto upvalCount = reader.ReadVariableInteger32();
        const auto localCount = reader.ReadVariableInteger32();
        if (reader.HasFailed() || !reader.CanRead(static_cast<size_t>(typeSize) + upvalCount))
            return result;
        reader.AdvanceBy(static_cast<size_t>(typeSize) + upvalCount);

        for (uint32_t i = 0; i < localCount && !reader.HasFailed(); ++i) {
            const auto typeByte = reader.Read<uint8_t>();
            const auto reg = reader.Read<uint8_t>();
            const auto startpc = reader.ReadVariableInteger32();
            const auto length = reader.ReadVariableInteger32();
            if (reader.HasFailed())
                break;
            const auto baseType = typeByte & ~LBC_TYPE_OPTIONAL_BIT;
            if (baseType == LBC_TYPE_ANY || baseType == LBC_TYPE_NIL)
                continue;
            if (baseType >= LBC_TYPE_TAGGED_USERDATA_BASE && baseType < LBC_TYPE_TAGGED_USERDATA_END &&
                (!lpFunc->userdataTypeNames || !IsValidTypeName((*lpFunc->userdataTypeNames)[baseType - LBC_TYPE_TAGGED_USERDATA_BASE])))
                continue;
            if (baseType > LBC_TYPE_BUFFER && baseType < LBC_TYPE_TAGGED_USERDATA_BASE)
                continue;
            const auto movedTo = [&](uint32_t pc) {
                return lpFunc->codeMovedTo.empty()
                           ? pc
                           : static_cast<uint32_t>(lpFunc->codeMovedTo[(std::min)(static_cast<size_t>(pc), lpFunc->codeMovedTo.size() - 1)]);
            };
            result.push_back({reg, movedTo(startpc), movedTo(startpc + length), GetBytecodeTypeName(typeByte, lpFunc->userdataTypeNames.get())});
        }
        return result;
    }

    std::optional<DeserializedBytecode> Deserialize(const std::string &bytecode);
};
