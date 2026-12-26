#include "Analysis/ConstantPropagation.hpp"

#include "Analysis/ProgramEquivalence.hpp"
#include "Deserializer.hpp"
#include "FloatingPointClassify.hpp"
#include "SSABuilder.hpp"
#include "SafetyGuard.hpp"

#include <algorithm>
#include <bit>
#include <bitset>
#include <cmath>
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <variant>
#include <vector>

namespace Fission::ConstantPropagationDetail {

    struct StringValue {
        std::string value;
        bool operator==(const StringValue &) const = default;
    };

    // a standard global nothing replaces, or a function of one; never nil or false
    struct SymbolValue {
        std::string path;
        bool operator==(const SymbolValue &) const = default;
    };

    struct TableValue {
        const LiftedInstruction *allocation = nullptr;
        bool operator==(const TableValue &) const = default;
    };

    struct ClosureValue {
        const LiftedInstruction *allocation = nullptr;
        LiftedFunction *function = nullptr;
        bool operator==(const ClosureValue &) const = default;
    };

    using Constant = std::variant<std::monostate, bool, double, StringValue, SymbolValue, TableValue, ClosureValue>;

    // Unknown: what it comes from has no value yet. Once that has, the result is a constant or Overdefined.
    enum class LatticeState { Unknown, Constant, Overdefined };

    struct Value {
        LatticeState state = LatticeState::Unknown;
        Constant constant{};

        static Value Known(Constant value) { return {LatticeState::Constant, std::move(value)}; }
        static Value Overdefined() { return {LatticeState::Overdefined, {}}; }

        template <typename T> [[nodiscard]] const T *As() const { return state == LatticeState::Constant ? std::get_if<T>(&constant) : nullptr; }
        [[nodiscard]] bool IsReference() const { return As<TableValue>() || As<ClosureValue>(); }
        [[nodiscard]] bool IsPrintable() const { return As<double>() || As<StringValue>(); }
    };

    static bool SameConstant(const Constant &left, const Constant &right) {
        if (left.index() != right.index())
            return false;
        if (const auto *number = std::get_if<double>(&left))
            return std::bit_cast<uint64_t>(*number) == std::bit_cast<uint64_t>(std::get<double>(right));
        return left == right;
    }

    static bool SameValue(const Value &left, const Value &right) {
        return left.state == right.state && (left.state != LatticeState::Constant || SameConstant(left.constant, right.constant));
    }

    static Value Join(Value left, const Value &right) {
        if (left.state == LatticeState::Unknown)
            return right;
        if (right.state == LatticeState::Unknown)
            return left;
        if (left.state == LatticeState::Overdefined || right.state == LatticeState::Overdefined)
            return Value::Overdefined();
        if (!SameConstant(left.constant, right.constant))
            return Value::Overdefined();
        return left;
    }

    static bool MergeInto(Value &destination, const Value &incoming) {
        Value merged = Join(destination, incoming);
        if (SameValue(merged, destination))
            return false;
        destination = std::move(merged);
        return true;
    }

    // What crosses a call: a table, a closure or a library function, never a plain constant.
    static Value AliasOnly(const Value &value) {
        return value.state != LatticeState::Constant || value.IsReference() || value.As<SymbolValue>() ? value : Value::Overdefined();
    }

    // The globals the program may change: those it writes by name, and all once it can reach them another way.
    struct GlobalFacts {
        bool exposed = false;
        std::unordered_set<std::string> written;

        [[nodiscard]] bool IsFixed(const std::string &name) const { return !exposed && !written.contains(name); }
    };

    struct FieldWrite {
        LiftedFunction *owner = nullptr;
        uint32_t block = 0;
        Value value;
    };

    struct TableState {
        LiftedFunction *owner = nullptr;
        int32_t allocationIndex = -1;
        uint32_t allocationBlock = 0;
        // the first instruction of its owner that hands it on, and the tables it is stored in
        int32_t firstUseIndex = std::numeric_limits<int32_t>::max();
        std::unordered_set<const LiftedInstruction *> holders;
        bool dynamicWrite = false;
        bool escaped = false;
        std::unordered_map<std::string, std::unordered_map<const LiftedInstruction *, FieldWrite>> fields;
    };

    // no FieldKey spells it
    static constexpr const char *kMetatableField = "metatable";

    struct ClosureState {
        std::vector<Value> captures;
        bool escaped = false;
    };

    struct FunctionState {
        bool reachable = false;
        // code out of sight calls it
        bool external = false;
        // a RETURN of it runs
        bool returned = false;
        std::vector<Value> parameters;
        std::vector<Value> upvalues;
        std::vector<Value> returns;
    };

    struct ProgramContext {
        std::unordered_map<LiftedFunction *, AnalyzedFunction *> analyzedFunctions;
        std::unordered_map<int32_t, LiftedFunction *> functionsByBytecodeId;
        std::unordered_map<LiftedFunction *, FunctionState> functions;
        std::vector<LiftedFunction *> functionOrder;
        std::unordered_map<const LiftedInstruction *, TableState> tables;
        std::unordered_map<const LiftedInstruction *, ClosureState> closures;
        GlobalFacts globals;
        LiftedFunction *root = nullptr;
        bool changed = false;
        // what is still unknown never gets a value
        bool finalized = false;
    };

    static void RegisterFunctions(AnalyzedFunction &root, ProgramContext &program) {
        std::vector<AnalyzedFunction *> pending{&root};
        while (!pending.empty()) {
            AnalyzedFunction &function = *pending.back();
            pending.pop_back();
            for (auto inner = function.innerFunctions.rbegin(); inner != function.innerFunctions.rend(); ++inner)
                pending.push_back(&*inner);
            LiftedFunction *lifted = function.lpLiftedFunction;
            if (!lifted || !lifted->lpDeserialized)
                continue;
            program.analyzedFunctions[lifted] = &function;
            program.functionOrder.push_back(lifted);
            program.functionsByBytecodeId[static_cast<int32_t>(lifted->lpDeserialized->bytecodeId)] = lifted;
            auto &state = program.functions[lifted];
            state.parameters.resize(lifted->numparams);
            state.upvalues.resize(lifted->lpDeserialized->nups);
        }
    }

    // Unknown code may from now on read, change and call what the value refers to, and all it leads to.
    static void Escape(ProgramContext &program, const Value &value) {
        if (!value.IsReference())
            return;
        std::vector<Value> pending{value};
        const auto lose = [&](std::vector<Value> &slots) {
            pending.insert(pending.end(), slots.begin(), slots.end());
            std::ranges::fill(slots, Value::Overdefined());
        };
        while (!pending.empty()) {
            const Value reached = std::move(pending.back());
            pending.pop_back();
            if (const auto *closure = reached.As<ClosureValue>()) {
                auto &state = program.closures[closure->allocation];
                if (state.escaped)
                    continue;
                state.escaped = true;
                program.changed = true;
                pending.insert(pending.end(), state.captures.begin(), state.captures.end());
                if (const auto target = program.functions.find(closure->function); target != program.functions.end() && !target->second.external) {
                    target->second.external = true;
                    target->second.reachable = true;
                    lose(target->second.parameters);
                    lose(target->second.upvalues);
                }
            } else if (const auto *table = reached.As<TableValue>()) {
                const auto found = program.tables.find(table->allocation);
                if (found == program.tables.end() || found->second.escaped)
                    continue;
                found->second.escaped = true;
                program.changed = true;
                for (const auto &[key, writes] : found->second.fields)
                    for (const auto &[write, stored] : writes)
                        pending.push_back(stored.value);
            }
        }
    }

    // Puts a value where `slot` holds it. A reference the slot cannot tell from another is out of sight from then on.
    static bool Flow(ProgramContext *program, Value &slot, const Value &incoming) {
        const Value held = slot;
        const bool grew = MergeInto(slot, incoming);
        if (program && slot.state == LatticeState::Overdefined) {
            Escape(*program, held);
            Escape(*program, incoming);
        }
        return grew;
    }

    static std::optional<std::string> FieldKey(const Constant &constant) {
        if (const auto *string = std::get_if<StringValue>(&constant))
            return "s:" + string->value;
        if (const auto *number = std::get_if<double>(&constant); number && !IsNaNDouble(*number))
            return "n:" + std::to_string(std::bit_cast<uint64_t>(*number == 0 ? 0.0 : *number));
        if (const auto *boolean = std::get_if<bool>(&constant))
            return *boolean ? "b:1" : "b:0";
        return std::nullopt;
    }

    // A read that cannot tell what it found: whatever the fields it may have read refer to is out of sight.
    static void LoseFields(ProgramContext &program, const Value &table, const Value &key) {
        const auto *held = table.As<TableValue>();
        const auto found = held ? program.tables.find(held->allocation) : program.tables.end();
        if (found == program.tables.end())
            return;
        const auto wanted = key.state == LatticeState::Constant ? FieldKey(key.constant) : std::nullopt;
        for (const auto &[name, writes] : found->second.fields)
            if (name != kMetatableField && (!wanted || *wanted == name))
                for (const auto &[write, stored] : writes)
                    Escape(program, stored.value);
    }

    // The first instruction of its owner past which other code may hold the table, by itself or through one it is stored in.
    static int32_t FirstUse(const ProgramContext &program, const LiftedInstruction *allocation) {
        std::vector<const LiftedInstruction *> pending{allocation};
        std::unordered_set<const LiftedInstruction *> visited{allocation};
        const LiftedFunction *owner = program.tables.at(allocation).owner;
        int32_t first = std::numeric_limits<int32_t>::max();
        while (!pending.empty()) {
            const TableState &state = program.tables.at(pending.back());
            pending.pop_back();
            // one of another function was handed the table before it could hold it
            if (state.owner != owner)
                continue;
            first = std::min(first, state.firstUseIndex);
            for (const auto *holder : state.holders)
                if (visited.insert(holder).second)
                    pending.push_back(holder);
        }
        return first;
    }

    static bool TakesReferences(const FunctionState &state) {
        return std::ranges::any_of(state.parameters, &Value::IsReference) || std::ranges::any_of(state.upvalues, &Value::IsReference);
    }

    static std::optional<Constant> DecodeConstant(const AnalyzedFunction &function, int32_t index) {
        const auto &constants = function.lpLiftedFunction->lpDeserialized->constants;
        if (index < 0 || static_cast<size_t>(index) >= constants.size())
            return std::nullopt;
        const auto &value = constants[static_cast<size_t>(index)];
        switch (value.kType) {
        case LUA_TNIL:
            return value.IsClassShape() ? std::nullopt : std::optional{Constant{std::monostate{}}};
        case LUA_TBOOLEAN:
            return Constant{std::get<bool>(value.constantData)};
        case LUA_TNUMBER:
            return Constant{std::get<double>(value.constantData)};
        case LUA_TSTRING:
            return Constant{StringValue{std::get<std::string>(value.constantData)}};
        default:
            return std::nullopt;
        }
    }

    static std::optional<std::string> DecodeString(const AnalyzedFunction &function, int32_t index) {
        const auto constant = DecodeConstant(function, index);
        const auto *text = constant ? std::get_if<StringValue>(&*constant) : nullptr;
        return text ? std::optional{text->value} : std::nullopt;
    }

    // The dotted name a GETGLOBAL or GETIMPORT loads.
    static std::optional<std::string> ImportPath(const AnalyzedFunction &function, const LiftedInstruction &instruction) {
        if (instruction.operation == LiftedOperation::GETGLOBAL && instruction.operands.size() > 1)
            return DecodeString(function, instruction.operands[1].value.imm.k);
        if (instruction.operation != LiftedOperation::GETIMPORT || instruction.operands.size() < 3)
            return std::nullopt;
        const uint32_t data = instruction.operands[2].value.imm.u;
        std::string path;
        for (uint32_t component = 0; component < data >> 30; ++component) {
            const auto name = DecodeString(function, static_cast<int32_t>((data >> (20 - component * 10)) & 1023));
            if (!name)
                return std::nullopt;
            if (component > 0)
                path += '.';
            path += *name;
        }
        return path;
    }

    // `_G` holds every global. A field of it read or stored by name is known; any other use may reach them all.
    static void NoteEnvironmentUses(const AnalyzedFunction &function, const LiftedInstruction &load, GlobalFacts &facts) {
        const SSARef environment{load.operands[0].value.reg, load.operands[0].ssaVersion};
        const auto users = function.users.find(environment);
        if (users == function.users.end())
            return;
        for (const auto *user : users->second) {
            const bool stores = user->operation == LiftedOperation::SETTABLEKS;
            const bool named = (stores || user->operation == LiftedOperation::GETTABLEKS) && user->operands.size() > 2;
            const auto field = named ? DecodeString(function, user->operands[2].value.imm.k) : std::nullopt;
            const bool stored = stores && named && SSARef{user->operands[0].value.reg, user->operands[0].ssaVersion} == environment;
            if (!field || *field == "_G" || stored) {
                facts.exposed = true;
                return;
            }
            if (stores)
                facts.written.insert(*field);
        }
    }

    static GlobalFacts CollectGlobals(const ProgramContext &program) {
        static const std::unordered_set<std::string> kReachEnvironment = {"getfenv", "setfenv", "loadstring"};
        GlobalFacts facts;
        for (const auto &[lifted, function] : program.analyzedFunctions) {
            for (const auto &constant : lifted->lpDeserialized->constants)
                if (constant.kType == LUA_TSTRING && kReachEnvironment.contains(std::get<std::string>(constant.constantData)))
                    facts.exposed = true;
            for (const auto &instruction : lifted->instructions) {
                if (instruction.operation == LiftedOperation::SETGLOBAL && instruction.operands.size() > 1) {
                    if (const auto name = DecodeString(*function, instruction.operands[1].value.imm.k))
                        facts.written.insert(*name);
                    else
                        facts.exposed = true;
                } else if (const auto path = ImportPath(*function, instruction); path && (*path == "_G" || path->ends_with("._G")))
                    NoteEnvironmentUses(*function, instruction, facts);
            }
        }
        return facts;
    }

    static bool LoadsBitLibrary(const AnalyzedFunction &function) {
        return std::ranges::any_of(function.lpLiftedFunction->instructions, [&](const LiftedInstruction &instruction) {
            const auto path = ImportPath(function, instruction);
            return path && (*path == "bit32" || path->starts_with("bit32."));
        });
    }

    static std::optional<bool> Truthiness(const Value &value) {
        if (value.state != LatticeState::Constant)
            return std::nullopt;
        if (std::holds_alternative<std::monostate>(value.constant))
            return false;
        const auto *boolean = std::get_if<bool>(&value.constant);
        return !boolean || *boolean;
    }

    static Value EvaluateArithmetic(LiftedOperation operation, const Value &left, const Value &right) {
        if (left.state == LatticeState::Overdefined || right.state == LatticeState::Overdefined)
            return Value::Overdefined();
        if (left.state != LatticeState::Constant || right.state != LatticeState::Constant)
            return {};
        const auto *a = std::get_if<double>(&left.constant);
        const auto *b = std::get_if<double>(&right.constant);
        if (!a || !b || !IsFiniteDouble(*a) || !IsFiniteDouble(*b))
            return Value::Overdefined();

        double result = 0;
        switch (operation) {
        case LiftedOperation::ADD:
        case LiftedOperation::ADDK:
            result = *a + *b;
            break;
        case LiftedOperation::SUB:
        case LiftedOperation::SUBK:
        case LiftedOperation::SUBRK:
            result = *a - *b;
            break;
        case LiftedOperation::MUL:
        case LiftedOperation::MULK:
            result = *a * *b;
            break;
        case LiftedOperation::DIV:
        case LiftedOperation::DIVK:
        case LiftedOperation::DIVRK:
            if (*b == 0)
                return Value::Overdefined();
            result = *a / *b;
            break;
        case LiftedOperation::IDIV:
        case LiftedOperation::IDIVK:
            if (*b == 0)
                return Value::Overdefined();
            result = std::floor(*a / *b);
            break;
        case LiftedOperation::MOD:
        case LiftedOperation::MODK:
            if (*b == 0)
                return Value::Overdefined();
            result = *a - std::floor(*a / *b) * *b;
            break;
        case LiftedOperation::POW:
            result = std::pow(*a, *b);
            break;
        case LiftedOperation::POWK:
            result = PowerByConstant(*a, *b);
            break;
        default:
            return Value::Overdefined();
        }
        if (!IsFiniteDouble(result))
            return Value::Overdefined();
        return Value::Known(result);
    }

    static std::optional<uint32_t> ToUint32(const Value &value) {
        const auto *number = value.As<double>();
        if (!number || !IsFiniteDouble(*number) || std::trunc(*number) != *number || std::abs(*number) > 9007199254740991.0)
            return std::nullopt;
        double reduced = std::fmod(*number, 4294967296.0);
        if (reduced < 0)
            reduced += 4294967296.0;
        return static_cast<uint32_t>(reduced);
    }

    static bool IsBitFunction(std::string_view name) {
        static constexpr std::string_view kFunctions[] = {"arshift", "band",   "bnot",    "bor",     "btest",  "bxor",    "countlz",
                                                          "countrz", "extract", "lrotate", "lshift", "replace", "rrotate", "rshift"};
        return std::ranges::contains(kFunctions, name);
    }

    static Value EvaluateBuiltin(const std::string &path, const std::vector<Value> &arguments) {
        if (std::ranges::any_of(arguments, [](const Value &argument) { return argument.state == LatticeState::Unknown; }))
            return {};
        if (path == "bit32.bnot" && arguments.size() == 1) {
            const auto value = ToUint32(arguments[0]);
            return value ? Value::Known(static_cast<double>(~*value)) : Value::Overdefined();
        }
        if ((path == "bit32.bxor" || path == "bit32.band" || path == "bit32.bor") && !arguments.empty()) {
            uint32_t result = path == "bit32.band" ? std::numeric_limits<uint32_t>::max() : 0;
            for (const auto &argument : arguments) {
                const auto value = ToUint32(argument);
                if (!value)
                    return Value::Overdefined();
                if (path == "bit32.bxor")
                    result ^= *value;
                else if (path == "bit32.band")
                    result &= *value;
                else
                    result |= *value;
            }
            return Value::Known(static_cast<double>(result));
        }
        if ((path == "bit32.lshift" || path == "bit32.rshift" || path == "bit32.arshift") && arguments.size() == 2) {
            const auto value = ToUint32(arguments[0]);
            const auto shift = ToUint32(arguments[1]);
            if (!value || !shift || *shift >= 32)
                return Value::Overdefined();
            if (path == "bit32.lshift")
                return Value::Known(static_cast<double>(*value << *shift));
            if (path == "bit32.rshift")
                return Value::Known(static_cast<double>(*value >> *shift));
            return Value::Known(static_cast<double>(static_cast<uint32_t>(static_cast<int32_t>(*value) >> *shift)));
        }
        return Value::Overdefined();
    }

    static std::optional<bool> EqualConstants(const Value &left, const Value &right) {
        if (left.state != LatticeState::Constant || right.state != LatticeState::Constant || left.IsReference() || right.IsReference() ||
            left.As<SymbolValue>() || right.As<SymbolValue>())
            return std::nullopt;
        const auto *a = left.As<double>();
        const auto *b = right.As<double>();
        if (a && b)
            return !IsNaNDouble(*a) && !IsNaNDouble(*b) && *a == *b;
        return left.constant == right.constant;
    }

    static std::optional<bool> CompareConstants(const Value &left, const Value &right, LiftedOperation operation) {
        if (operation == LiftedOperation::JUMPIFEQ || operation == LiftedOperation::JUMPIFNOTEQ) {
            const auto equal = EqualConstants(left, right);
            return equal ? std::optional{*equal == (operation == LiftedOperation::JUMPIFEQ)} : std::nullopt;
        }
        const auto *a = left.As<double>();
        const auto *b = right.As<double>();
        if (!a || !b)
            return std::nullopt;
        const bool ordered = !IsNaNDouble(*a) && !IsNaNDouble(*b);
        switch (operation) {
        case LiftedOperation::JUMPIFLT:
            return ordered && *a < *b;
        case LiftedOperation::JUMPIFLE:
            return ordered && *a <= *b;
        case LiftedOperation::JUMPIFNOTLT:
            return !(ordered && *a < *b);
        case LiftedOperation::JUMPIFNOTLE:
            return !(ordered && *a <= *b);
        default:
            return std::nullopt;
        }
    }

    static bool IsCall(LiftedOperation operation) { return operation == LiftedOperation::CALL || operation == LiftedOperation::CALLFB; }

    static bool IsFastcall(LiftedOperation operation) {
        return operation == LiftedOperation::FASTCALL || operation == LiftedOperation::FASTCALL1 || operation == LiftedOperation::FASTCALL2 ||
               operation == LiftedOperation::FASTCALL2K || operation == LiftedOperation::FASTCALL3;
    }

    // Calls `visit(reference)` for each register the instruction takes as one of a range, as SSA numbered them.
    template <typename Visit> static void ForEachRangeRead(const AnalyzedFunction &function, const LiftedInstruction &instruction, Visit &&visit) {
        const auto uses = function.implicitUses.find(&instruction);
        if (uses == function.implicitUses.end() || instruction.operands.empty())
            return;
        int32_t first = instruction.operands[0].value.reg;
        if (IsCall(instruction.operation))
            ++first;
        else if (instruction.operation == LiftedOperation::CONCAT || instruction.operation == LiftedOperation::SETLIST) {
            if (instruction.operands.size() < 2)
                return;
            first = instruction.operands[1].value.reg;
        }
        for (size_t index = 0; index < uses->second.size(); ++index)
            visit(SSARef{first + static_cast<int32_t>(index), uses->second[index]});
    }

    static void Materialize(AnalyzedFunction &function, LiftedInstruction &instruction, const SSARef &destination, const Constant &constant) {
        LiftedOperand dest{};
        dest.type = LiftedOperandType::Register;
        dest.value.reg = destination.regIndex;
        dest.ssaVersion = destination.version;
        LiftedOperand value{};
        const auto *number = std::get_if<double>(&constant);
        if (number && IsFiniteDouble(*number) && !(*number == 0 && std::signbit(*number)) && std::trunc(*number) == *number &&
            *number >= std::numeric_limits<int32_t>::min() && *number <= std::numeric_limits<int32_t>::max()) {
            value.type = LiftedOperandType::ImmediateInteger;
            value.value.imm.n = static_cast<int32_t>(*number);
        } else {
            LuauConstant stored{};
            if (number) {
                stored.kType = LUA_TNUMBER;
                stored.constantData = *number;
            } else {
                stored.kType = LUA_TSTRING;
                stored.constantData = std::get<StringValue>(constant).value;
            }
            auto &constants = function.lpLiftedFunction->lpDeserialized->constants;
            constants.push_back(std::move(stored));
            value.type = LiftedOperandType::ImmediateConstant;
            value.value.imm.k = static_cast<int32_t>(constants.size() - 1);
        }
        instruction.operation = LiftedOperation::LOAD;
        instruction.operands = {dest, value};
        instruction.instructionRemarks.reset();
    }

    static std::optional<uint32_t> StringConstantIndex(AnalyzedFunction &function, const std::string &value) {
        auto &constants = function.lpLiftedFunction->lpDeserialized->constants;
        for (size_t i = 0; i < std::min<size_t>(constants.size(), 1024); ++i)
            if (constants[i].kType == LUA_TSTRING && std::get<std::string>(constants[i].constantData) == value)
                return static_cast<uint32_t>(i);
        if (constants.size() >= 1024)
            return std::nullopt;
        LuauConstant constant{};
        constant.kType = LUA_TSTRING;
        constant.constantData = value;
        constants.push_back(std::move(constant));
        return static_cast<uint32_t>(constants.size() - 1);
    }

    static LiftedInstruction *FindSingleUseTableRead(AnalyzedFunction &function, LiftedOperand operand) {
        while (operand.type == LiftedOperandType::Register && function.IsSingleUse(operand)) {
            LiftedInstruction *definition = function.GetDefinition(operand);
            if (!definition)
                return nullptr;
            if (definition->operation == LiftedOperation::MOVE && definition->operands.size() > 1) {
                operand = definition->operands[1];
                continue;
            }
            if (definition->operation == LiftedOperation::GETTABLE || definition->operation == LiftedOperation::GETTABLEKS ||
                definition->operation == LiftedOperation::GETTABLEN)
                return definition;
            return nullptr;
        }
        return nullptr;
    }

    static bool CollectStableDependencies(const AnalyzedFunction &function, const SSARef &reference, std::vector<SSARef> &dependencies) {
        const auto definition = function.definitionMap.find(reference);
        if (definition == function.definitionMap.end())
            return false;
        const LiftedInstruction &instruction = *definition->second;
        for (const auto &operand : instruction.operands)
            if (operand.type == LiftedOperandType::Register) {
                const SSARef dependency{operand.value.reg, operand.ssaVersion};
                if (dependency != reference)
                    dependencies.push_back(dependency);
            }
        if (!IsCall(instruction.operation))
            return true;
        if (!function.implicitUses.contains(&instruction) || instruction.operands.empty())
            return false;
        ForEachRangeRead(function, instruction, [&](const SSARef &argument) { dependencies.push_back(argument); });
        return true;
    }

    static bool IsStableReference(const AnalyzedFunction &function, const SSARef &reference, std::unordered_map<SSARef, bool> &memo) {
        if (const auto found = memo.find(reference); found != memo.end())
            return found->second;
        struct Frame {
            SSARef reference;
            std::vector<SSARef> dependencies;
            size_t next = 0;
            bool stable = false;
        };
        std::vector<Frame> stack;
        std::unordered_set<SSARef> active;
        const auto push = [&](const SSARef &current) {
            Frame frame{};
            frame.reference = current;
            frame.stable = CollectStableDependencies(function, current, frame.dependencies);
            active.insert(current);
            stack.push_back(std::move(frame));
        };
        push(reference);
        while (!stack.empty()) {
            Frame &frame = stack.back();
            if (!frame.stable || frame.next == frame.dependencies.size()) {
                const bool stable = frame.stable;
                memo[frame.reference] = stable;
                active.erase(frame.reference);
                stack.pop_back();
                if (!stack.empty() && !stable)
                    stack.back().stable = false;
                continue;
            }
            const SSARef dependency = frame.dependencies[frame.next++];
            if (const auto found = memo.find(dependency); found != memo.end()) {
                if (!found->second)
                    frame.stable = false;
            } else if (active.contains(dependency)) {
                frame.stable = false;
            } else {
                push(dependency);
            }
        }
        return memo[reference];
    }

    // One function's SSA values over the edges that can run. With a `program` it takes part in the whole: calls it can follow give
    // and take tables and closures, and whatever leaves its sight escapes. Without one the function is judged alone.
    class FunctionEvaluation {
      public:
        FunctionEvaluation(AnalyzedFunction &function, const GlobalFacts &globals, ProgramContext *program)
            : m_function(function), m_code(function.lpLiftedFunction->instructions), m_globals(globals), m_program(program),
              m_state(program ? &program->functions.at(function.lpLiftedFunction) : nullptr) {
            m_executable.assign(function.basicBlocks.size(), 0);
            m_blockOf.assign(m_code.size(), -1);
            for (const auto &block : function.basicBlocks)
                if (block.lpHead)
                    for (const auto *at = block.lpHead; at <= block.lpTail; ++at)
                        m_blockOf[static_cast<size_t>(at - m_code.data())] = static_cast<int32_t>(block.dwBlockId);
            for (const auto &[reference, instruction] : function.definitionMap) {
                m_definitions[instruction].push_back(reference);
                m_values.try_emplace(reference);
            }
            m_opaque = SharedCells(m_code);
            // SSA can bind a body laid out ahead of its latch to what a loop register held before the loop; a numeric body copies the
            // index into the registers just above
            for (const auto &instruction : m_code) {
                const bool generic = instruction.operation == LiftedOperation::FORGLOOP;
                if ((!generic && instruction.operation != LiftedOperation::FORNLOOP) || instruction.operands.size() < 3)
                    continue;
                const int32_t base = instruction.operands[0].value.reg;
                const int32_t end = base + 3 + (generic ? std::max(instruction.operands[2].value.imm.n & 0xFF, 1) : 3);
                for (int32_t reg = base; reg < end && reg < 256; ++reg)
                    m_opaque.set(static_cast<size_t>(reg));
            }
        }

        void Evaluate() {
            if (m_executable.empty())
                return;
            if (m_program)
                for (size_t reg = 0; reg < m_state->parameters.size(); ++reg)
                    if (m_opaque.test(reg))
                        Escape(*m_program, m_state->parameters[reg]);
            m_executable.front() = 1;
            bool changed = true;
            while (changed) {
                CheckDecompileDeadline();
                changed = false;
                for (auto &block : m_function.basicBlocks) {
                    if (!m_executable[block.dwBlockId])
                        continue;
                    for (const auto &phi : block.phiNodes)
                        changed |= EvaluatePhi(block, phi);
                    if (block.lpHead)
                        for (auto *instruction = block.lpHead; instruction <= block.lpTail; ++instruction)
                            changed |= EvaluateInstruction(*instruction);
                    changed |= MarkEdges(block);
                }
            }
            if (m_program)
                RecordReturns();
        }

        // Replaces whatever always computes one number or string by that constant.
        size_t FoldConstants() {
            // a FASTCALL runs its builtin on its own operands; the fallback CALL's argument setup has to keep matching them
            std::vector<uint8_t> guarded(m_code.size(), 0);
            std::unordered_map<size_t, size_t> guardOf;
            for (size_t at = 0; at < m_code.size(); ++at) {
                const auto &guard = m_code[at];
                const size_t skip = guard.operation == LiftedOperation::FASTCALL ? 1 : 2;
                if (!IsFastcall(guard.operation) || guard.operands.size() <= skip || guard.operands[skip].value.imm.n < 0)
                    continue;
                const size_t call = at + 1 + static_cast<size_t>(guard.operands[skip].value.imm.n);
                for (size_t inside = at + 1; inside < call && inside < m_code.size(); ++inside)
                    guarded[inside] = 1;
                guardOf[call] = at;
            }
            size_t folded = 0;
            std::unordered_set<const LiftedInstruction *> known;
            std::unordered_map<SSARef, bool> memo;
            for (size_t at = 0; at < m_code.size(); ++at) {
                auto &instruction = m_code[at];
                if (guarded[at] || !IsFoldable(instruction.operation))
                    continue;
                const auto *result = SingleResult(instruction);
                if (!result)
                    continue;
                const Value value = m_values.at(*result);
                if (!value.IsPrintable() || !IsStableReference(m_function, *result, memo))
                    continue;
                if (IsCall(instruction.operation)) {
                    if (!StandsForOneValue(at))
                        continue;
                    if (const auto guard = guardOf.find(at); guard != guardOf.end()) {
                        auto &fastcall = m_code[guard->second];
                        fastcall.operation = LiftedOperation::NOP;
                        fastcall.operands.clear();
                        fastcall.instructionRemarks.reset();
                    }
                }
                Materialize(m_function, instruction, *result, value.constant);
                known.insert(&instruction);
                ++folded;
            }
            // what only folded instructions read is gone with them
            const auto &locals = m_function.lpLiftedFunction->lpDeserialized->locvars;
            for (size_t at = 0; folded > 0 && at < m_code.size(); ++at) {
                auto &load = m_code[at];
                if (guarded[at] || load.operation != LiftedOperation::LOAD || load.operands.size() < 2 || load.operands[1].type == LiftedOperandType::Register)
                    continue;
                const auto *result = SingleResult(load);
                const auto users = result ? m_function.users.find(*result) : m_function.users.end();
                if (users == m_function.users.end() || users->second.empty() ||
                    !std::ranges::all_of(users->second, [&](const LiftedInstruction *user) { return known.contains(user); }) ||
                    std::ranges::any_of(locals, [&](const LuauLocalVar &local) {
                        return local.reg == result->regIndex && local.startpc <= static_cast<int64_t>(at) + 1 && local.endpc > static_cast<int64_t>(at);
                    }))
                    continue;
                load.operation = LiftedOperation::NOP;
                load.operands.clear();
                load.instructionRemarks.reset();
            }
            return folded;
        }

        // Loads a library function by its own name where the program reads it back out of a table to call it for a constant.
        size_t NameBuiltins() {
            size_t named = 0;
            for (auto &call : m_code) {
                if (!IsCall(call.operation) || call.operands.empty())
                    continue;
                const auto *result = SingleResult(call);
                const Value callee = Read(call.operands[0]);
                const auto *symbol = callee.As<SymbolValue>();
                if (!result || !symbol || !symbol->path.starts_with("bit32.") || !m_values.at(*result).IsPrintable())
                    continue;
                LiftedInstruction *source = FindSingleUseTableRead(m_function, call.operands[0]);
                const auto library = source ? StringConstantIndex(m_function, "bit32") : std::nullopt;
                const auto member = library ? StringConstantIndex(m_function, symbol->path.substr(symbol->path.find('.') + 1)) : std::nullopt;
                if (!member)
                    continue;
                LiftedOperand cached{};
                cached.type = LiftedOperandType::ImmediateConstant;
                cached.value.imm.k = static_cast<int32_t>(*library);
                LiftedOperand path{};
                path.type = LiftedOperandType::ImmediateAux;
                path.value.imm.u = (2u << 30) | (*library << 20) | (*member << 10);
                const LiftedOperand destination = source->operands[0];
                source->operation = LiftedOperation::GETIMPORT;
                source->operands = {destination, cached, path};
                source->instructionRemarks.reset();
                ++named;
            }
            return named;
        }

      private:
        AnalyzedFunction &m_function;
        std::vector<LiftedInstruction> &m_code;
        const GlobalFacts &m_globals;
        ProgramContext *m_program;
        FunctionState *m_state;
        std::unordered_map<const LiftedInstruction *, std::vector<SSARef>> m_definitions;
        std::unordered_map<SSARef, Value> m_values;
        // registers something writes behind SSA's back
        std::bitset<256> m_opaque;
        std::vector<int32_t> m_blockOf;
        std::vector<uint8_t> m_executable;
        std::unordered_set<uint64_t> m_executableEdges;

        [[nodiscard]] uint32_t BlockOf(const LiftedInstruction &instruction) const {
            return static_cast<uint32_t>(m_blockOf[static_cast<size_t>(&instruction - m_code.data())]);
        }

        static uint64_t EdgeKey(uint32_t from, uint32_t to) { return (static_cast<uint64_t>(from) << 32) | to; }

        static bool IsFoldable(LiftedOperation operation) {
            switch (operation) {
            case LiftedOperation::MOVE:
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
            case LiftedOperation::SUBRK:
            case LiftedOperation::DIVRK:
            case LiftedOperation::AND:
            case LiftedOperation::OR:
            case LiftedOperation::ANDK:
            case LiftedOperation::ORK:
            case LiftedOperation::NOT:
            case LiftedOperation::MINUS:
            case LiftedOperation::CALL:
            case LiftedOperation::CALLFB:
                return true;
            default:
                return false;
            }
        }

        // The one value an instruction that can run defines.
        [[nodiscard]] const SSARef *SingleResult(const LiftedInstruction &instruction) const {
            const int32_t block = m_blockOf[static_cast<size_t>(&instruction - m_code.data())];
            if (block < 0 || !m_executable[static_cast<size_t>(block)])
                return nullptr;
            const auto defined = m_definitions.find(&instruction);
            return defined != m_definitions.end() && defined->second.size() == 1 ? &defined->second.front() : nullptr;
        }

        [[nodiscard]] Value Settled(const Value &value) const {
            return m_program && m_program->finalized && value.state == LatticeState::Unknown ? Value::Overdefined() : value;
        }

        [[nodiscard]] Value Read(const SSARef &reference) const {
            if (const auto known = m_values.find(reference); known != m_values.end())
                return known->second;
            // version 0 is the value at the function's entry
            if (m_program && reference.version == 0 && reference.regIndex < m_state->parameters.size() && !m_opaque.test(reference.regIndex))
                return Settled(m_state->parameters[reference.regIndex]);
            return Value::Overdefined();
        }

        [[nodiscard]] Value Read(const LiftedOperand &operand) const {
            switch (operand.type) {
            case LiftedOperandType::ImmediateNil:
                return Value::Known(std::monostate{});
            case LiftedOperandType::ImmediateBool:
                return Value::Known(operand.value.imm.b);
            case LiftedOperandType::ImmediateInteger:
                return Value::Known(static_cast<double>(operand.value.imm.n));
            case LiftedOperandType::ImmediateConstant:
                if (auto constant = DecodeConstant(m_function, operand.value.imm.k))
                    return Value::Known(std::move(*constant));
                return Value::Overdefined();
            case LiftedOperandType::Register:
                return Read(SSARef{operand.value.reg, operand.ssaVersion});
            default:
                return Value::Overdefined();
            }
        }

        bool Define(const SSARef &reference, const Value &value) {
            Value &slot = m_values[reference];
            if (!m_opaque.test(reference.regIndex))
                return Flow(m_program, slot, value);
            if (m_program)
                Escape(*m_program, value);
            return MergeInto(slot, Value::Overdefined());
        }

        bool EvaluatePhi(const BasicBlock &block, const LiftedInstruction &phi) {
            const auto defined = m_definitions.find(&phi);
            if (defined == m_definitions.end())
                return false;
            bool changed = false;
            const auto take = [&](const LiftedOperand &input) {
                for (const auto &reference : defined->second)
                    changed |= Define(reference, Read(input));
            };
            for (size_t index = 0; index < block.predecessors.size() && index + 1 < phi.operands.size(); ++index)
                if (m_executableEdges.contains(EdgeKey(block.predecessors[index], block.dwBlockId)))
                    take(phi.operands[index + 1]);
            if (block.dwBlockId == 0 && phi.operands.size() > block.predecessors.size() + 1)
                take(phi.operands.back());
            return changed;
        }

        bool EvaluateInstruction(LiftedInstruction &instruction) {
            static const std::vector<SSARef> kNone;
            const auto defined = m_definitions.find(&instruction);
            const auto &results = defined == m_definitions.end() ? kNone : defined->second;
            if (IsCall(instruction.operation))
                return EvaluateCall(instruction, results);
            bool changed = false;
            for (const auto &reference : results)
                changed |= Define(reference, Result(instruction, reference));
            if (m_program)
                TrackReferences(instruction, results);
            return changed;
        }

        [[nodiscard]] std::optional<SymbolValue> ImportSymbol(const LiftedInstruction &instruction) const {
            auto path = ImportPath(m_function, instruction);
            if (!path || !m_globals.IsFixed(path->substr(0, path->find('.'))))
                return std::nullopt;
            if (*path == "setmetatable" || *path == "bit32" || (path->starts_with("bit32.") && IsBitFunction(std::string_view{*path}.substr(6))))
                return SymbolValue{std::move(*path)};
            return std::nullopt;
        }

        [[nodiscard]] Value TableKey(const LiftedInstruction &instruction) const {
            if (instruction.operands.size() < 3)
                return Value::Overdefined();
            if (instruction.operation == LiftedOperation::GETTABLEN || instruction.operation == LiftedOperation::SETTABLEN)
                return Value::Known(static_cast<double>(instruction.operands[2].value.imm.n + 1));
            return Read(instruction.operands[2]);
        }

        [[nodiscard]] Value ResolveField(const LiftedInstruction &instruction, const Value &table, const Value &key) const {
            if (table.state == LatticeState::Unknown || key.state == LatticeState::Unknown)
                return {};
            if (table.state != LatticeState::Constant || key.state != LatticeState::Constant)
                return Value::Overdefined();
            if (const auto *library = table.As<SymbolValue>()) {
                const auto *name = key.As<StringValue>();
                return library->path == "bit32" && name && IsBitFunction(name->value) && m_globals.IsFixed("bit32")
                           ? Value::Known(SymbolValue{"bit32." + name->value})
                           : Value::Overdefined();
            }
            const auto *held = table.As<TableValue>();
            const auto name = FieldKey(key.constant);
            if (!m_program || !held || !name)
                return Value::Overdefined();
            const auto found = m_program->tables.find(held->allocation);
            if (found == m_program->tables.end() || found->second.dynamicWrite || found->second.escaped)
                return Value::Overdefined();
            const TableState &state = found->second;
            const auto field = state.fields.find(*name);
            if (field == state.fields.end())
                return Value::Overdefined();
            // Every store has to come between the allocation and the read on one straight way: in the read's own block, or for a table
            // another run made, in the entry block ahead of whatever hands it on.
            const bool own = state.owner == m_function.lpLiftedFunction;
            const uint32_t block = own ? BlockOf(instruction) : m_program->analyzedFunctions.at(state.owner)->basicBlocks.front().dwBlockId;
            if (state.allocationBlock != block)
                return Value::Overdefined();
            int32_t end = own ? instruction.instructionIndex : std::numeric_limits<int32_t>::max();
            if (!own || TakesReferences(*m_state))
                end = std::min(end, FirstUse(*m_program, held->allocation));
            Value result{};
            for (const auto &[write, stored] : field->second) {
                if (stored.owner != state.owner || stored.block != block || write->instructionIndex <= state.allocationIndex || write->instructionIndex >= end)
                    return Value::Overdefined();
                if (stored.value.state == LatticeState::Unknown)
                    return Settled({});
                result = Join(std::move(result), stored.value);
            }
            return AliasOnly(result);
        }

        Value ReadField(const LiftedInstruction &instruction, const Value &table, const Value &key) {
            Value found = ResolveField(instruction, table, key);
            if (m_program && found.state == LatticeState::Overdefined)
                LoseFields(*m_program, table, key);
            return found;
        }

        Value MakeClosure(const LiftedInstruction &instruction) {
            const auto &operands = instruction.operands;
            LiftedFunction *target = nullptr;
            int32_t id = -1;
            // the lifted children are deduplicated per proto, so an inner function's position is not the subfunction index
            if (const auto &subfunctions = m_function.lpLiftedFunction->lpDeserialized->subfunctions; instruction.operation == LiftedOperation::NEWCLOSURE) {
                const int32_t index = operands.size() > 1 ? operands[1].value.imm.k : -1;
                if (index >= 0 && static_cast<size_t>(index) < subfunctions.size() && subfunctions[static_cast<size_t>(index)])
                    id = static_cast<int32_t>(subfunctions[static_cast<size_t>(index)]->bytecodeId);
            } else if (operands.size() > 2)
                id = operands[2].value.imm.n;
            if (const auto known = m_program->functionsByBytecodeId.find(id); known != m_program->functionsByBytecodeId.end())
                target = known->second;

            std::vector<Value> captures;
            const auto first = m_code.begin() + (&instruction - m_code.data()) + 1;
            for (auto capture = first; capture != m_code.end() && capture->operation == LiftedOperation::CAPTURE; ++capture)
                captures.push_back(Captured(*capture));
            if (!target) {
                for (const auto &capture : captures)
                    Escape(*m_program, capture);
                return Value::Overdefined();
            }
            auto &state = m_program->closures[&instruction];
            if (state.captures.size() < captures.size())
                state.captures.resize(captures.size());
            for (size_t index = 0; index < captures.size(); ++index) {
                m_program->changed |= Flow(m_program, state.captures[index], captures[index]);
                NoteUse(captures[index], instruction);
                if (state.escaped)
                    Escape(*m_program, captures[index]);
            }
            return Value::Known(ClosureValue{&instruction, target});
        }

        [[nodiscard]] Value Captured(const LiftedInstruction &capture) const {
            if (capture.operands.size() < 2)
                return Value::Overdefined();
            const int32_t mode = EffectiveCaptureMode(capture);
            if (mode == LCT_VAL)
                return Read(capture.operands[1]);
            // a cell some function writes comes from a register captured by reference, or its slot here holds that write
            const size_t index = capture.operands[1].value.reg;
            return mode == LCT_UPVAL && index < m_state->upvalues.size() ? Settled(m_state->upvalues[index]) : Value::Overdefined();
        }

        Value Result(LiftedInstruction &instruction, const SSARef &destination) {
            const auto operand = [&](size_t index) {
                return index < instruction.operands.size() ? Read(instruction.operands[index]) : Value::Overdefined();
            };
            // `and` and `or` give one of their operands
            const auto select = [&](bool rightWhen) {
                const Value left = operand(1);
                const auto truthy = Truthiness(left);
                return !truthy ? left : *truthy == rightWhen ? operand(2) : left;
            };
            switch (instruction.operation) {
            case LiftedOperation::LOAD:
            case LiftedOperation::LOADNJUMP:
            case LiftedOperation::MOVE:
                return operand(1);
            case LiftedOperation::GETGLOBAL:
            case LiftedOperation::GETIMPORT:
                if (auto symbol = ImportSymbol(instruction))
                    return Value::Known(std::move(*symbol));
                return Value::Overdefined();
            case LiftedOperation::GETUPVAL:
                if (const size_t index = instruction.operands.size() > 1 ? instruction.operands[1].value.imm.u : SIZE_MAX;
                    m_program && index < m_state->upvalues.size())
                    return Settled(m_state->upvalues[index]);
                return Value::Overdefined();
            case LiftedOperation::NEWTABLE:
            case LiftedOperation::DUPTABLE: {
                if (!m_program)
                    return Value::Overdefined();
                auto [found, inserted] = m_program->tables.try_emplace(&instruction);
                if (inserted) {
                    found->second.owner = m_function.lpLiftedFunction;
                    found->second.allocationIndex = instruction.instructionIndex;
                    found->second.allocationBlock = BlockOf(instruction);
                    m_program->changed = true;
                }
                return Value::Known(TableValue{&instruction});
            }
            case LiftedOperation::NEWCLOSURE:
            case LiftedOperation::DUPCLOSURE:
                return m_program ? MakeClosure(instruction) : Value::Overdefined();
            case LiftedOperation::GETTABLE:
            case LiftedOperation::GETTABLEKS:
            case LiftedOperation::GETTABLEN:
                return ReadField(instruction, operand(1), TableKey(instruction));
            case LiftedOperation::NAMECALL:
                return destination.regIndex == instruction.operands[0].value.reg + 1 ? operand(1) : ReadField(instruction, operand(1), operand(2));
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
            case LiftedOperation::SUBRK:
            case LiftedOperation::DIVRK:
                return EvaluateArithmetic(instruction.operation, operand(1), operand(2));
            case LiftedOperation::AND:
            case LiftedOperation::ANDK:
                return select(true);
            case LiftedOperation::OR:
            case LiftedOperation::ORK:
                return select(false);
            case LiftedOperation::NOT: {
                const Value value = operand(1);
                const auto truthy = Truthiness(value);
                return truthy ? Value::Known(!*truthy) : value;
            }
            case LiftedOperation::MINUS: {
                const Value value = operand(1);
                if (value.state == LatticeState::Unknown)
                    return value;
                const auto *number = value.As<double>();
                return number && IsFiniteDouble(*number) ? Value::Known(-*number) : Value::Overdefined();
            }
            default:
                return Value::Overdefined();
            }
        }

        // From this instruction on, code outside this run of the function may hold the table.
        void NoteUse(const Value &value, const LiftedInstruction &instruction) {
            const auto *table = value.As<TableValue>();
            const auto found = table ? m_program->tables.find(table->allocation) : m_program->tables.end();
            if (found == m_program->tables.end() || found->second.owner != m_function.lpLiftedFunction ||
                instruction.instructionIndex >= found->second.firstUseIndex)
                return;
            found->second.firstUseIndex = instruction.instructionIndex;
            m_program->changed = true;
        }

        void MarkDynamic(TableState &table) {
            m_program->changed |= !table.dynamicWrite;
            table.dynamicWrite = true;
        }

        void RecordField(const LiftedInstruction *allocation, const std::string &name, const LiftedInstruction &write, const Value &stored) {
            auto &table = m_program->tables.at(allocation);
            const auto [found, inserted] = table.fields[name].try_emplace(&write);
            if (inserted) {
                found->second.owner = m_function.lpLiftedFunction;
                found->second.block = BlockOf(write);
                m_program->changed = true;
            }
            m_program->changed |= Flow(m_program, found->second.value, stored);
            if (const auto *inner = stored.As<TableValue>())
                if (const auto held = m_program->tables.find(inner->allocation); held != m_program->tables.end())
                    m_program->changed |= held->second.holders.insert(allocation).second;
            if (table.escaped)
                Escape(*m_program, stored);
        }

        void RecordTableWrite(const LiftedInstruction &instruction) {
            if (instruction.operands.size() < 3)
                return;
            const Value stored = Read(instruction.operands[0]);
            const Value target = Read(instruction.operands[1]);
            const Value key = TableKey(instruction);
            if (target.state == LatticeState::Unknown || key.state == LatticeState::Unknown)
                return;
            Escape(*m_program, key);
            if (const auto *library = target.As<SymbolValue>())
                m_program->changed |= m_program->globals.written.insert(library->path.substr(0, library->path.find('.'))).second;
            const auto *table = target.As<TableValue>();
            const auto name = table && key.state == LatticeState::Constant ? FieldKey(key.constant) : std::nullopt;
            if (table && !name)
                MarkDynamic(m_program->tables.at(table->allocation));
            if (name)
                RecordField(table->allocation, *name, instruction, stored);
            else
                Escape(*m_program, stored);
        }

        // What an instruction does to the tables and closures it reads. One not known to keep them in sight lets them out.
        void TrackReferences(const LiftedInstruction &instruction, const std::vector<SSARef> &results) {
            const auto &operands = instruction.operands;
            switch (instruction.operation) {
            case LiftedOperation::NOP:
            case LiftedOperation::LOAD:
            case LiftedOperation::LOADNJUMP:
            case LiftedOperation::MOVE:
            case LiftedOperation::GETTABLEKS:
            case LiftedOperation::GETTABLEN:
            case LiftedOperation::NAMECALL:
            case LiftedOperation::NEWCLOSURE:
            case LiftedOperation::DUPCLOSURE:
            case LiftedOperation::CAPTURE:
            case LiftedOperation::RETURN:
            case LiftedOperation::JUMP:
            case LiftedOperation::JUMPIF:
            case LiftedOperation::JUMPIFNOT:
            case LiftedOperation::JUMPXEQK:
            // a table in sight has no metamethod to answer these
            case LiftedOperation::JUMPIFEQ:
            case LiftedOperation::JUMPIFNOTEQ:
            case LiftedOperation::LENGTH:
            case LiftedOperation::NOT:
            // its CALL takes the same values
            case LiftedOperation::FASTCALL:
            case LiftedOperation::FASTCALL1:
            case LiftedOperation::FASTCALL2:
            case LiftedOperation::FASTCALL2K:
            case LiftedOperation::FASTCALL3:
                return;
            case LiftedOperation::GETTABLE:
                if (operands.size() > 2)
                    Escape(*m_program, Read(operands[2]));
                return;
            case LiftedOperation::AND:
            case LiftedOperation::OR:
            case LiftedOperation::ANDK:
            case LiftedOperation::ORK:
                if (const Value chosen = results.empty() ? Value::Overdefined() : m_values.at(results.front()); chosen.state != LatticeState::Unknown)
                    for (size_t index = 1; index < operands.size(); ++index)
                        if (const Value taken = Read(operands[index]); !SameValue(taken, chosen))
                            Escape(*m_program, taken);
                return;
            case LiftedOperation::SETTABLE:
            case LiftedOperation::SETTABLEKS:
            case LiftedOperation::SETTABLEN:
                RecordTableWrite(instruction);
                return;
            case LiftedOperation::SETLIST:
                if (!operands.empty()) {
                    const Value target = Read(operands[0]);
                    if (const auto *table = target.As<TableValue>())
                        MarkDynamic(m_program->tables.at(table->allocation));
                }
                break;
            case LiftedOperation::SETUPVAL:
                if (operands.size() > 1 && operands[1].value.imm.u < m_state->upvalues.size())
                    m_program->changed |= Flow(m_program, m_state->upvalues[operands[1].value.imm.u], Value::Overdefined());
                Escape(*m_program, operands.empty() ? Value{} : Read(operands[0]));
                return;
            default:
                for (size_t index = 0; index < operands.size(); ++index)
                    if (operands[index].type == LiftedOperandType::Register && SSABuilder::GetRegisterAccess(instruction, index) == AccessType::Read)
                        Escape(*m_program, Read(operands[index]));
                break;
            }
            ForEachRangeRead(m_function, instruction, [&](const SSARef &item) { Escape(*m_program, Read(item)); });
        }

        // Whether the values a call takes up to the top of the stack are those SSA lists: the last comes from a function giving one.
        [[nodiscard]] bool TakesListed(const LiftedInstruction &call) const {
            if (call.operands.size() < 2)
                return false;
            if (call.operands[1].value.imm.n != 0)
                return true;
            std::optional<SSARef> last;
            ForEachRangeRead(m_function, call, [&](const SSARef &argument) { last = argument; });
            const auto producer = last ? m_function.definitionMap.find(*last) : m_function.definitionMap.end();
            if (producer == m_function.definitionMap.end() || !IsCall(producer->second->operation) || producer->second->operands.empty())
                return false;
            const Value callee = Read(producer->second->operands[0]);
            const auto *symbol = callee.As<SymbolValue>();
            return symbol && symbol->path.starts_with("bit32.");
        }

        // `setmetatable(t, {})` leaves `t` as it was; any other metatable lets code out of sight answer for it.
        Value SetMetatable(const LiftedInstruction &call, const std::vector<Value> &arguments) {
            if (!m_program)
                return Value::Overdefined();
            if (std::ranges::any_of(arguments, [](const Value &argument) { return argument.state == LatticeState::Unknown; }))
                return {};
            const auto *table = arguments.empty() ? nullptr : arguments[0].As<TableValue>();
            const auto *metatable = arguments.size() == 2 && TakesListed(call) ? arguments[1].As<TableValue>() : nullptr;
            const auto blank = metatable ? m_program->tables.find(metatable->allocation) : m_program->tables.end();
            if (table && blank != m_program->tables.end() && metatable->allocation != table->allocation && !blank->second.escaped &&
                !blank->second.dynamicWrite && blank->second.fields.empty() && metatable->allocation->operation == LiftedOperation::NEWTABLE)
                RecordField(table->allocation, kMetatableField, call, arguments[1]);
            else
                for (const auto &argument : arguments)
                    Escape(*m_program, argument);
            return table ? arguments[0] : Value::Overdefined();
        }

        bool EvaluateCall(const LiftedInstruction &call, const std::vector<SSARef> &results) {
            if (call.operands.empty())
                return false;
            const Value callee = Read(call.operands[0]);
            if (callee.state == LatticeState::Unknown)
                return false;
            std::vector<Value> arguments;
            ForEachRangeRead(m_function, call, [&](const SSARef &argument) { arguments.push_back(Read(argument)); });
            if (const auto *closure = callee.As<ClosureValue>(); closure && m_program)
                return FollowCall(call, *closure, arguments, results);

            Value result = Value::Overdefined();
            if (const auto *symbol = callee.As<SymbolValue>())
                result = symbol->path == "setmetatable" ? SetMetatable(call, arguments)
                         : TakesListed(call)            ? EvaluateBuiltin(symbol->path, arguments)
                                                        : Value::Overdefined();
            else if (m_program) {
                Escape(*m_program, callee);
                for (const auto &argument : arguments)
                    Escape(*m_program, argument);
            }
            if (results.size() != 1) {
                if (m_program && !results.empty())
                    Escape(*m_program, result);
                result = Value::Overdefined();
            }
            bool changed = false;
            for (const auto &reference : results)
                changed |= Define(reference, result);
            return changed;
        }

        bool FollowCall(const LiftedInstruction &call, const ClosureValue &closure, const std::vector<Value> &arguments, const std::vector<SSARef> &results) {
            auto &target = m_program->functions.at(closure.function);
            m_program->changed |= !target.reachable;
            target.reachable = true;
            for (size_t index = 0; index < target.parameters.size(); ++index)
                m_program->changed |=
                    Flow(m_program, target.parameters[index], index < arguments.size() ? AliasOnly(arguments[index]) : Value::Overdefined());
            for (size_t index = 0; index < arguments.size(); ++index) {
                NoteUse(arguments[index], call);
                if (index >= target.parameters.size())
                    Escape(*m_program, arguments[index]);
            }
            const std::vector<Value> captures = m_program->closures[closure.allocation].captures;
            for (size_t index = 0; index < target.upvalues.size(); ++index)
                m_program->changed |= Flow(m_program, target.upvalues[index], index < captures.size() ? AliasOnly(captures[index]) : Value::Overdefined());

            const bool open = call.operands.size() < 3 || call.operands[2].value.imm.n == 0;
            for (size_t index = 1; open && index < target.returns.size(); ++index)
                Escape(*m_program, target.returns[index]);
            bool changed = false;
            for (const auto &reference : results) {
                const auto index = static_cast<size_t>(reference.regIndex - call.operands[0].value.reg);
                const Value returned = !target.returned ? Value{} : index < target.returns.size() ? AliasOnly(target.returns[index]) : Value::Overdefined();
                changed |= Define(reference, Settled(returned));
            }
            return changed;
        }

        void RecordReturns() {
            std::vector<const LiftedInstruction *> exits;
            size_t count = m_state->returns.size();
            for (size_t at = 0; at < m_code.size(); ++at)
                if (m_code[at].operation == LiftedOperation::RETURN && m_blockOf[at] >= 0 && m_executable[static_cast<size_t>(m_blockOf[at])]) {
                    exits.push_back(&m_code[at]);
                    const auto uses = m_function.implicitUses.find(&m_code[at]);
                    count = std::max(count, uses == m_function.implicitUses.end() ? 0 : uses->second.size());
                }
            if (exits.empty())
                return;
            m_program->changed |= !m_state->returned || count > m_state->returns.size();
            m_state->returned = true;
            m_state->returns.resize(count);
            for (const auto *exit : exits) {
                std::vector<Value> values;
                ForEachRangeRead(m_function, *exit, [&](const SSARef &value) { values.push_back(Read(value)); });
                values.resize(count, Value::Overdefined());
                for (size_t index = 0; index < count; ++index) {
                    m_program->changed |= Flow(m_program, m_state->returns[index], values[index]);
                    NoteUse(values[index], *exit);
                    if (m_state->external || m_function.lpLiftedFunction == m_program->root)
                        Escape(*m_program, values[index]);
                }
            }
        }

        // Whether the tested jump is taken, when what it tests is known.
        [[nodiscard]] std::optional<bool> EvaluateBranch(const LiftedInstruction &test) const {
            const auto operand = [&](size_t index) { return index < test.operands.size() ? Read(test.operands[index]) : Value::Overdefined(); };
            switch (test.operation) {
            case LiftedOperation::JUMPIF:
                return Truthiness(operand(0));
            case LiftedOperation::JUMPIFNOT: {
                const auto truthy = Truthiness(operand(0));
                return truthy ? std::optional{!*truthy} : std::nullopt;
            }
            case LiftedOperation::JUMPXEQK: {
                if (test.operands.size() < 4)
                    return std::nullopt;
                const auto equal = EqualConstants(operand(0), operand(2));
                return equal ? std::optional{*equal != test.operands[3].value.imm.b} : std::nullopt;
            }
            default:
                return test.operands.size() < 3 ? std::nullopt : CompareConstants(operand(0), operand(2), test.operation);
            }
        }

        bool MarkEdges(const BasicBlock &block) {
            bool changed = false;
            const auto mark = [&](uint32_t successor) {
                if (successor >= m_executable.size())
                    return;
                changed |= m_executableEdges.insert(EdgeKey(block.dwBlockId, successor)).second || !m_executable[successor];
                m_executable[successor] = 1;
            };
            if (block.bTerminator == BlockTerminator::Conditional && block.lpTail && block.ifStatementTrue && block.ifStatementFalse &&
                block.lpTail->operation != LiftedOperation::FORNLOOP && block.lpTail->operation != LiftedOperation::FORGLOOP) {
                const auto taken = EvaluateBranch(*block.lpTail);
                if (taken.value_or(true))
                    mark(*block.ifStatementTrue);
                if (!taken.value_or(false))
                    mark(*block.ifStatementFalse);
            } else
                for (const uint32_t successor : block.successors)
                    mark(successor);
            return changed;
        }

        // Whether one constant can stand for the call: it takes a fixed list and gives one value. Asked for all it gives, a builtin
        // gives one too, once the instruction taking it is told the count.
        bool StandsForOneValue(size_t at) {
            const auto &operands = m_code[at].operands;
            if (operands.size() < 3 || operands[1].value.imm.n == 0)
                return false;
            return operands[2].value.imm.n == 2 || (operands[2].value.imm.n == 0 && CountTaken(at));
        }

        bool CountTaken(size_t producer) {
            const int32_t last = m_code[producer].operands[0].value.reg;
            const auto *end = m_function.basicBlocks[BlockOf(m_code[producer])].lpTail;
            for (auto *taker = &m_code[producer]; taker != end;) {
                ++taker;
                if (taker->operation == LiftedOperation::NOP || IsFastcall(taker->operation))
                    continue;
                const bool list = taker->operation == LiftedOperation::SETLIST;
                const size_t count = list ? 2 : 1;
                if ((!list && !IsCall(taker->operation) && taker->operation != LiftedOperation::RETURN) || taker->operands.size() <= count ||
                    taker->operands[count].value.imm.n != 0)
                    return false;
                const int32_t first = taker->operands[list ? 1 : 0].value.reg + (IsCall(taker->operation) ? 1 : 0);
                if (first > last)
                    return false;
                taker->operands[count].value.imm.n = last - first + 2;
                return true;
            }
            return false;
        }
    };

    // Runs every function that can run until nothing more is learnt, then once more taking what is still unknown for anything.
    static bool Settle(ProgramContext &program) {
        constexpr size_t kRounds = 40;
        for (size_t round = 0; round < kRounds; ++round) {
            program.changed = false;
            for (LiftedFunction *lifted : program.functionOrder)
                if (program.functions.at(lifted).reachable)
                    FunctionEvaluation{*program.analyzedFunctions.at(lifted), program.globals, &program}.Evaluate();
            if (program.changed)
                continue;
            if (program.finalized)
                return true;
            program.finalized = true;
        }
        return false;
    }

} // namespace Fission::ConstantPropagationDetail

namespace Fission {

    ConstantPropagationStats ConstantPropagation::Run(AnalyzedFunction &function) {
        using ConstantPropagationDetail::FunctionEvaluation;
        ConstantPropagationDetail::ProgramContext program{};
        ConstantPropagationDetail::RegisterFunctions(function, program);
        program.root = function.lpLiftedFunction;
        program.functions[program.root].reachable = true;
        program.globals = ConstantPropagationDetail::CollectGlobals(program);

        // tables and closures are only followed to find a bit32 function in them
        const bool followed = program.globals.IsFixed("bit32") && std::ranges::any_of(program.functionOrder, [&](LiftedFunction *lifted) {
                                  return ConstantPropagationDetail::LoadsBitLibrary(*program.analyzedFunctions.at(lifted));
                              });
        const bool settled = followed && ConstantPropagationDetail::Settle(program);
        program.globals.exposed |= followed && !settled;

        ConstantPropagationStats stats{};
        for (LiftedFunction *lifted : program.functionOrder) {
            AnalyzedFunction &analyzed = *program.analyzedFunctions.at(lifted);
            if (settled && program.functions.at(lifted).reachable) {
                FunctionEvaluation evaluation{analyzed, program.globals, &program};
                evaluation.Evaluate();
                stats.foldedInstructions += evaluation.NameBuiltins();
            }
            FunctionEvaluation evaluation{analyzed, program.globals, nullptr};
            evaluation.Evaluate();
            stats.foldedInstructions += evaluation.FoldConstants();
        }
        return stats;
    }

} // namespace Fission
