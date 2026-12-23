//
// Created by Dottik on 22/12/2026.
//

#pragma once

#include "BytecodeLifter.hpp"
#include "Deserializer.hpp"
#include "InlineCallRecovery.hpp"

#include <algorithm>
#include <array>
#include <bitset>
#include <cstddef>
#include <cstdint>
#include <map>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

#include <boost/unordered/unordered_flat_map.hpp>

namespace Fission {

// What the code of one function cannot tell about itself.
class ChunkFacts {
  public:
    explicit ChunkFacts(const InlineSourceMap &chunk) {
        using Upvalue = std::pair<const DeserializedFunction *, int32_t>;
        std::vector<Upvalue> written;
        std::map<Upvalue, std::vector<Upvalue>> passed;
        for (const auto &entry : chunk.lifted) {
            const DeserializedFunction *function = entry.first;
            m_writtenUpvalues.try_emplace(function);
            m_plainEnvironment = m_plainEnvironment && std::ranges::none_of(function->constants, [](const LuauConstant &constant) {
                                     const auto *name = std::get_if<std::string>(&constant.constantData);
                                     return name && (*name == "getfenv" || *name == "setfenv" || *name == "loadstring" || *name == "_G");
                                 });
            const DeserializedFunction *child = nullptr;
            int32_t next = 0;
            for (const auto &instruction : entry.second->instructions) {
                const auto &operands = instruction.operands;
                m_plainGlobals |= instruction.operation == LiftedOperation::GETGLOBAL;
                m_optimized |= instruction.operation == LiftedOperation::GETIMPORT || instruction.operation == LiftedOperation::DUPCLOSURE;
                if (instruction.operation == LiftedOperation::NEWCLOSURE || instruction.operation == LiftedOperation::DUPCLOSURE) {
                    child = ClosureProto(*function, instruction);
                    next = 0;
                } else if (instruction.operation == LiftedOperation::SETUPVAL && operands.size() > 1) {
                    written.emplace_back(function, operands[1].value.imm.n);
                } else if (instruction.operation == LiftedOperation::CAPTURE) {
                    const int32_t slot = next++;
                    if (!child || operands.size() < 2)
                        continue;
                    if (const int32_t mode = EffectiveCaptureMode(instruction); mode == LCT_REF)
                        written.emplace_back(child, slot);
                    else if (mode == LCT_UPVAL)
                        passed[Upvalue{function, operands[1].value.reg}].emplace_back(child, slot);
                }
            }
        }
        while (!written.empty()) {
            const Upvalue upvalue = written.back();
            written.pop_back();
            const auto known = m_writtenUpvalues.find(upvalue.first);
            if (known == m_writtenUpvalues.end() || upvalue.second < 0 || upvalue.second >= 256 || known->second.test(static_cast<size_t>(upvalue.second)))
                continue;
            known->second.set(static_cast<size_t>(upvalue.second));
            if (const auto on = passed.find(upvalue); on != passed.end())
                written.insert(written.end(), on->second.begin(), on->second.end());
        }
    }

    // No metatable can sit on the globals: nothing names the environment or loads code.
    [[nodiscard]] bool PlainEnvironment() const { return m_plainEnvironment; }

    // The compiler ran at level 0: it reads globals one by one, and shares no closure.
    [[nodiscard]] bool Unoptimized() const { return m_plainGlobals && !m_optimized; }

    // The compiler ran above level 0, where a dead local's register goes to the next local.
    [[nodiscard]] bool Optimized() const { return m_optimized; }

    // Whether anything may write the upvalue once it is captured.
    [[nodiscard]] bool UpvalueWritten(const DeserializedFunction *function, int32_t index) const {
        const auto known = m_writtenUpvalues.find(function);
        return known == m_writtenUpvalues.end() || index < 0 || index >= 256 || known->second.test(static_cast<size_t>(index));
    }

    // Whether resolving the import may run code: neither a global nor a field of a standard library does.
    [[nodiscard]] bool ImportRunsCode(const DeserializedFunction &function, const LiftedInstruction &lookup) const {
        if (!m_plainEnvironment || lookup.operands.size() < 3)
            return true;
        const uint32_t path = lookup.operands[2].value.imm.u;
        if (path >> 30 == 1)
            return false;
        const size_t root = (path >> 20) & 1023;
        const auto *name =
            path >> 30 == 2 && root < function.constants.size() ? std::get_if<std::string>(&function.constants[root].constantData) : nullptr;
        static constexpr std::array<std::string_view, 11> kLibraries{"bit32", "buffer", "coroutine", "debug", "math", "os",
                                                                    "string", "table", "task", "utf8", "vector"};
        return !name || std::ranges::none_of(kLibraries, [&](std::string_view library) { return library == *name; });
    }

  private:
    static const DeserializedFunction *ClosureProto(const DeserializedFunction &function, const LiftedInstruction &closure) {
        const int64_t index = closure.operands.size() > 1 ? static_cast<int64_t>(closure.operands[1].value.imm.k) : -1;
        if (index < 0)
            return nullptr;
        if (closure.operation == LiftedOperation::NEWCLOSURE)
            return static_cast<size_t>(index) < function.subfunctions.size() ? function.subfunctions[static_cast<size_t>(index)] : nullptr;
        if (static_cast<size_t>(index) >= function.constants.size())
            return nullptr;
        const auto *proto = std::get_if<LuauProto>(&function.constants[static_cast<size_t>(index)].constantData);
        return proto ? *proto : nullptr;
    }

    bool m_plainEnvironment = true, m_plainGlobals = false, m_optimized = false;
    boost::unordered_flat_map<const DeserializedFunction *, std::bitset<256>> m_writtenUpvalues;
};

} // namespace Fission
