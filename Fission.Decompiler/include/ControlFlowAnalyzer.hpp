//
// Created by Dottik on 30/11/2025.
//

#pragma once
#include <array>
#include <functional>
#include <set>

#include "AbstractSyntaxTree/ASTNode.hpp"
#include "Analysis/LoopInfo.hpp"
#include "BytecodeLifter.hpp"
#include "Deserializer.hpp"
#include "FissionDebugNotes.hpp"
#include "LuauIdentifiers.hpp"

#include <boost/unordered/unordered_flat_map.hpp>
#include <bitset>
#include <boost/unordered/unordered_flat_set.hpp>
#include <cctype>
#include <format>
#include <map>
#include <queue>
#include <sstream>
#include <unordered_set>
#include <utility>

enum class BlockType {
    Standard,

    IfHeader,   // The start of an 'if' (has conditional branches).
    LoopHeader, // top of a loop (where the negative jump would land (must be determined using a LoopLatch block)).
    LoopLatch,  // bottom of a loop (negative jump).

    Break,    // jumps out of the current loop context.
    Continue, // jumps to a LoopLatch/LoopHeader.
    Return,   // exits running procedure.
    Dead,     // dead block, unused/ unlinked from graph.
    Error
};

enum class BlockTerminator {
    Fallthrough,   // executes into next block without change in control flow.
    Unconditional, // JUMP without a condition.
    Conditional,   // JUMPIF/JUMPIFNOT (goes to A or B).
    Return,        // RETURN exits the running function
    Error
};

enum class LoopBlockFlags {
    WhileLoop = 1 << 1,
    ForNumericLoop = 1 << 2,
    ForGeneralLoop = 1 << 3,
    ForGeneralLoop_Pairs = 1 << 4,
    ForGeneralLoop_Indexed = 1 << 5,
    RepeatUntilLoop = 1 << 6
};

constexpr LoopBlockFlags operator|(LoopBlockFlags lhs, LoopBlockFlags rhs) {
    return static_cast<LoopBlockFlags>(static_cast<uint32_t>(lhs) | static_cast<uint32_t>(rhs));
}

constexpr LoopBlockFlags operator&(uint32_t lhs, LoopBlockFlags rhs) {
    return static_cast<LoopBlockFlags>(static_cast<uint32_t>(lhs) & static_cast<uint32_t>(rhs));
}

constexpr LoopBlockFlags operator&(LoopBlockFlags lhs, LoopBlockFlags rhs) {
    return static_cast<LoopBlockFlags>(static_cast<uint32_t>(lhs) & static_cast<uint32_t>(rhs));
}

constexpr LoopBlockFlags operator~(LoopBlockFlags flag) { return static_cast<LoopBlockFlags>(~static_cast<uint32_t>(flag)); }

inline LoopBlockFlags &operator|=(LoopBlockFlags &lhs, LoopBlockFlags rhs) {
    lhs = lhs | rhs;
    return lhs;
}

inline LoopBlockFlags &operator&=(LoopBlockFlags &lhs, LoopBlockFlags rhs) {
    lhs = lhs & rhs;
    return lhs;
}

struct BasicBlock {
    std::uint32_t dwBlockId = 0x0;
    std::uint32_t dwBlockFlags = 0x0;
    BlockType bType = BlockType::Error;
    BlockTerminator bTerminator = BlockTerminator::Error;
    bool bBypassed = false; // empty and taken out of the graph; control still passes through it
    LiftedInstruction *lpHead = nullptr;
    LiftedInstruction *lpTail = nullptr;

    std::vector<std::uint32_t> successors;
    std::vector<std::uint32_t> predecessors;
    std::vector<std::string> analysisNotes;

    std::vector<LiftedInstruction> phiNodes;

    std::optional<uint32_t> ifStatementTrue;  // if expr then --[[ this ]] end
    std::optional<uint32_t> ifStatementFalse; // if expr then --[[  ]] else --[[ what we care about ]] end

    std::optional<uint32_t> loopHeader; // contains loop header block idx.
    std::optional<uint32_t> loopLatch;  // contains loop latch block idx.
    std::optional<uint32_t> loopExit;   // contains loop exit block idx.
};

struct SSARef {
    uint8_t regIndex;
    int version;

    bool operator==(const SSARef &other) const { return regIndex == other.regIndex && version == other.version; }
    SSARef() = default;
    SSARef(int32_t reg, int32_t ver) : regIndex(reg), version(ver) {}
};

namespace std {
    template <> struct hash<SSARef> {
        std::size_t operator()(const SSARef &k) const {
            std::size_t h1 = std::hash<uint8_t>{}(k.regIndex);
            std::size_t h2 = std::hash<int32_t>{}(k.version);

            return h1 ^ (h2 << 1);
        }
    };
} // namespace std

// A map over SSA values. Versions are dense per register, so once nothing is added or removed for a while a lookup is a table read.
template <typename T> class SSAValueMap {
    using Map = boost::unordered_flat_map<SSARef, T, std::hash<SSARef>>;

  public:
    using iterator = typename Map::iterator;
    using const_iterator = typename Map::const_iterator;

    SSAValueMap() = default;
    SSAValueMap(const SSAValueMap &other) : m_map(other.m_map) {}
    SSAValueMap(SSAValueMap &&other) noexcept : m_map(std::move(other.m_map)) { other.Changed(); }
    SSAValueMap &operator=(const SSAValueMap &other) {
        m_map = other.m_map;
        Changed();
        return *this;
    }
    SSAValueMap &operator=(SSAValueMap &&other) noexcept {
        m_map = std::move(other.m_map);
        Changed();
        other.Changed();
        return *this;
    }

    iterator begin() { return m_map.begin(); }
    iterator end() { return m_map.end(); }
    const_iterator begin() const { return m_map.begin(); }
    const_iterator end() const { return m_map.end(); }
    [[nodiscard]] size_t size() const { return m_map.size(); }
    [[nodiscard]] bool empty() const { return m_map.empty(); }

    iterator find(const SSARef &ref) { return Locate(ref); }
    const_iterator find(const SSARef &ref) const { return Locate(ref); }
    [[nodiscard]] bool contains(const SSARef &ref) const { return Locate(ref) != m_map.end(); }
    const T &at(const SSARef &ref) const { return m_map.at(ref); }

    T &operator[](const SSARef &ref) {
        const size_t before = m_map.size();
        T &value = m_map[ref];
        if (m_map.size() != before)
            Changed();
        return value;
    }
    void erase(const SSARef &ref) {
        if (m_map.erase(ref) != 0)
            Changed();
    }
    void erase(iterator at) {
        m_map.erase(at);
        Changed();
    }
    void clear() {
        m_map.clear();
        Changed();
    }

  private:
    mutable Map m_map;
    mutable std::vector<iterator> m_table;
    mutable std::vector<uint32_t> m_offsets;
    mutable size_t m_lookups = 0;

    void Changed() {
        m_lookups = 0;
        m_offsets.clear();
    }

    iterator Locate(const SSARef &ref) const {
        if (m_offsets.empty()) {
            if (++m_lookups * 4 < m_map.size())
                return m_map.find(ref);
            Index();
        }
        const uint32_t first = m_offsets[ref.regIndex];
        if (ref.version < 0 || static_cast<uint32_t>(ref.version) >= m_offsets[ref.regIndex + 1] - first)
            return ref.version < 0 ? m_map.find(ref) : m_map.end();
        return m_table[first + static_cast<uint32_t>(ref.version)];
    }

    void Index() const {
        m_offsets.assign(257, 0);
        for (const auto &[ref, value] : m_map)
            if (ref.version >= 0)
                m_offsets[ref.regIndex + 1] = (std::max)(m_offsets[ref.regIndex + 1], static_cast<uint32_t>(ref.version) + 1);
        for (size_t reg = 0; reg < 256; ++reg)
            m_offsets[reg + 1] += m_offsets[reg];
        m_table.assign(m_offsets[256], m_map.end());
        for (auto at = m_map.begin(); at != m_map.end(); ++at)
            if (at->first.version >= 0)
                m_table[m_offsets[at->first.regIndex] + static_cast<uint32_t>(at->first.version)] = at;
    }
};

struct AnalyzedFunction {
    LiftedFunction *lpLiftedFunction; // not owned by structure.
    std::vector<BasicBlock> basicBlocks;

    boost::unordered_flat_map<SSARef, LiftedInstruction *, std::hash<SSARef>> definitionMap;
    boost::unordered_flat_map<const LiftedInstruction *, std::vector<int32_t>> implicitUses;

    std::vector<AnalyzedFunction> innerFunctions;

    SSAValueMap<int32_t> useCounts;
    // definitionMap laid out per register by version, for GetDefinition
    mutable std::vector<LiftedInstruction *> m_definitionIndex;
    mutable std::array<uint32_t, 257> m_definitionOffsets{};
    mutable size_t m_definitionIndexed = 0;

    [[nodiscard]] LiftedInstruction *GetDefinition(const LiftedOperand &operand) const {
        // only SSA construction writes the map, and each write adds a key, so its size tells a stale index
        if (m_definitionIndexed != definitionMap.size())
            IndexDefinitions();
        const uint8_t reg = static_cast<uint8_t>(operand.value.reg);
        const int32_t version = operand.ssaVersion;
        if (version < 0 || static_cast<uint32_t>(version) >= m_definitionOffsets[reg + 1] - m_definitionOffsets[reg])
            return nullptr;
        return m_definitionIndex[m_definitionOffsets[reg] + static_cast<uint32_t>(version)];
    }

    void IndexDefinitions() const {
        std::array<uint32_t, 256> counts{};
        for (const auto &[ref, definition] : definitionMap)
            if (ref.version >= 0)
                counts[ref.regIndex] = (std::max)(counts[ref.regIndex], static_cast<uint32_t>(ref.version) + 1);
        m_definitionOffsets[0] = 0;
        for (size_t reg = 0; reg < 256; ++reg)
            m_definitionOffsets[reg + 1] = m_definitionOffsets[reg] + counts[reg];
        m_definitionIndex.assign(m_definitionOffsets[256], nullptr);
        for (const auto &[ref, definition] : definitionMap)
            if (ref.version >= 0)
                m_definitionIndex[m_definitionOffsets[ref.regIndex] + static_cast<uint32_t>(ref.version)] = definition;
        m_definitionIndexed = definitionMap.size();
    }

    [[nodiscard]] bool IsConsumedByPhi(const LiftedOperand &op) const {
        if (op.type != LiftedOperandType::Register)
            return false;

        if (!phiConsumed) {
            phiConsumed.emplace();
            for (const auto &[ref, list] : users)
                if (std::ranges::any_of(list, [](const LiftedInstruction *inst) { return inst->operation == LiftedOperation::PHI; }))
                    phiConsumed->insert(ref);
        }
        return phiConsumed->contains({op.value.reg, op.ssaVersion});
    }

    [[nodiscard]] int32_t GetUseCount(const LiftedOperand &op) const {
        if (op.type != LiftedOperandType::Register)
            return 0;
        const auto it = useCounts.find({op.value.reg, op.ssaVersion});
        return (it != useCounts.end()) ? it->second : 0;
    }

    [[nodiscard]] int32_t UseCount(const SSARef &ref) const {
        const auto it = useCounts.find(ref);
        return it != useCounts.end() ? it->second : 0;
    }

    [[nodiscard]] bool IsSingleUse(const LiftedOperand &op) const { return GetUseCount(op) == 1; }

    [[nodiscard]] bool IsSimpleOrConstant(const LiftedOperand &op) const {
        const auto *def = GetDefinition(op);
        if (!def)
            return false;

        switch (def->operation) {
        case LiftedOperation::LOAD:
        case LiftedOperation::MOVE:      // simple aliases
        case LiftedOperation::GETUPVAL:  // upvalue reads are usually safe to inline
        case LiftedOperation::GETIMPORT: // global reads (standard)
        case LiftedOperation::GETGLOBAL:
            return true;
        default:
            return false;
        }
    }

    [[nodiscard]] int32_t GetBlockId(const LiftedInstruction *inst) const {
        for (const auto &block : basicBlocks) {
            if (!block.lpHead)
                continue;
            if (inst >= block.lpHead && inst <= block.lpTail) {
                return static_cast<int32_t>(block.dwBlockId);
            }
        }
        return -1;
    }

    // written only through SetVariableName, which keeps variableNameIndex in step
    std::unordered_map<SSARef, std::string> variableNames;
    // the shadow-suffixed name the debug-local pass gave the local opening at (register, startpc)
    std::map<std::pair<int32_t, int32_t>, std::string> debugLocalNames;
    // the registers each variableNames name is held by; a holder's stamp orders it against snapshots taken earlier
    struct VariableNameIndex {
        struct Holder {
            uint8_t reg;
            uint32_t refs;
            uint64_t stamp;
            // a holder dropped while snapshots share the index stays for them, hidden from snapshots taken from then on
            uint64_t removed;
            bool Alive() const { return removed == UINT64_MAX; }
        };
        boost::unordered_flat_map<std::string, std::vector<Holder>> holders;
        uint64_t stamp = 0;
        const void *owner = nullptr;

        bool Visible(const std::string &name, const std::bitset<256> &defined, uint64_t limit) const {
            const auto it = holders.find(name);
            if (it == holders.end())
                return false;
            for (const auto &holder : it->second)
                if (holder.stamp <= limit && holder.removed > limit && defined.test(holder.reg))
                    return true;
            return false;
        }
        bool Holds(const std::string &name) const {
            const auto it = holders.find(name);
            return it != holders.end() && std::ranges::any_of(it->second, &Holder::Alive);
        }
        void Add(const std::string &name, uint8_t reg) {
            auto &list = holders[name];
            if (const auto holder = std::ranges::find_if(list, [&](const Holder &h) { return h.reg == reg && h.Alive(); }); holder != list.end())
                ++holder->refs;
            else
                list.push_back({reg, 1, ++stamp, UINT64_MAX});
        }
        // a shared index keeps the dropped holder for the snapshots reading it
        void Drop(const std::string &name, uint8_t reg, bool shared) {
            const auto list = holders.find(name);
            const auto holder = std::ranges::find_if(list->second, [&](const Holder &h) { return h.reg == reg && h.Alive(); });
            if (holder->refs > 1)
                --holder->refs;
            else if (shared)
                holder->removed = ++stamp;
            else {
                list->second.erase(holder);
                if (list->second.empty())
                    holders.erase(list);
            }
        }
    };
    std::shared_ptr<VariableNameIndex> variableNameIndex;
    std::unordered_map<int32_t, std::string> upvalueNames;
    // Parent-provided capture names survive PopulateNames.
    std::unordered_map<int32_t, std::string> upvalueNameOverrides;

    std::unordered_map<int, std::string> globalRegNames;
    // ssaOverrides with its names indexed the way variableNames are, so seeds share the index instead of copying the names
    class NameOverrides {
    public:
        NameOverrides() = default;
        NameOverrides(const NameOverrides &other) : m_map(other.m_map), m_index(other.m_index ? std::make_shared<VariableNameIndex>(*other.m_index) : nullptr) {}
        NameOverrides(NameOverrides &&) = default;
        NameOverrides &operator=(const NameOverrides &other) {
            if (this != &other)
                *this = NameOverrides(other);
            return *this;
        }
        NameOverrides &operator=(NameOverrides &&) = default;

        auto begin() const { return m_map.begin(); }
        auto end() const { return m_map.end(); }
        auto find(const SSARef &ref) const { return m_map.find(ref); }
        bool contains(const SSARef &ref) const { return m_map.contains(ref); }
        const std::string &at(const SSARef &ref) const { return m_map.at(ref); }
        bool Holds(const std::string &name) const { return m_index && m_index->Holds(name); }
        const std::shared_ptr<VariableNameIndex> &Index() const { return m_index; }

        void Set(const SSARef &ref, const std::string &name) {
            const auto [it, inserted] = m_map.try_emplace(ref, name);
            if (!inserted) {
                if (it->second == name)
                    return;
                Own().Drop(it->second, ref.regIndex, m_index.use_count() > 1);
                it->second = name;
            }
            Own().Add(name, ref.regIndex);
        }
        bool Emplace(const SSARef &ref, const std::string &name) {
            const bool inserted = m_map.try_emplace(ref, name).second;
            if (inserted)
                Own().Add(name, ref.regIndex);
            return inserted;
        }
        void Erase(const SSARef &ref) {
            const auto it = m_map.find(ref);
            if (it == m_map.end())
                return;
            Own().Drop(it->second, ref.regIndex, m_index.use_count() > 1);
            m_map.erase(it);
        }
        void Clear() {
            m_map.clear();
            m_index.reset();
        }

    private:
        VariableNameIndex &Own() {
            if (!m_index)
                m_index = std::make_shared<VariableNameIndex>();
            return *m_index;
        }
        std::unordered_map<SSARef, std::string> m_map;
        std::shared_ptr<VariableNameIndex> m_index;
    };
    NameOverrides ssaOverrides;

    // Suffix own names that collide with lexically visible outer bindings.
    std::string nameSuffix;
    // read-only once seeded; siblings seeded from the same parent state share one set
    struct SharedNames {
        std::shared_ptr<const boost::unordered_flat_set<std::string>> names;
        // the parent's variableNames as of the seed: holders stamped by then on registers defined then
        std::shared_ptr<const VariableNameIndex> versions;
        std::bitset<256> defined;
        uint64_t limit = 0;
        // the parent's ssaOverrides, read the same way
        std::shared_ptr<const VariableNameIndex> overrides;
        uint64_t overridesLimit = 0;
        // what the parent itself saw of the functions around it
        std::shared_ptr<const SharedNames> outer;
        bool contains(const std::string &name) const {
            for (const auto *at = this; at; at = at->outer.get())
                if ((at->names && at->names->contains(name)) || (at->versions && at->versions->Visible(name, at->defined, at->limit)) ||
                    (at->overrides && at->overrides->Visible(name, at->defined, at->overridesLimit)))
                    return true;
            return false;
        }
        bool operator==(const SharedNames &) const = default;
    } enclosingNames;
    // Maps suffixed names to their original spelling for diagnostics.
    std::unordered_map<std::string, std::string> disambiguatedNames;

    static bool IsAutoNameShaped(const std::string &s) {
        size_t i = 0;
        while (i < s.size() && s[i] == '_')
            ++i;
        if (i >= s.size() || s[i++] != 'v' || i >= s.size() || !std::isdigit(static_cast<unsigned char>(s[i])))
            return false;
        while (i < s.size() && std::isdigit(static_cast<unsigned char>(s[i])))
            ++i;
        while (i < s.size()) {
            if (s[i++] != '_' || i >= s.size() || !std::isdigit(static_cast<unsigned char>(s[i])))
                return false;
            while (i < s.size() && std::isdigit(static_cast<unsigned char>(s[i])))
                ++i;
        }
        return true;
    }

    static bool IsIdentifier(const std::string &s) { return Fission::IsValidLuauIdentifier(s); }

    // `arg0`, `_arg1`: the generated parameter names.
    static bool IsParameterNameShaped(const std::string &s) {
        const size_t start = s.find_first_not_of('_');
        return start != std::string::npos && s.compare(start, 3, "arg") == 0 && start + 3 < s.size() &&
               std::all_of(s.begin() + static_cast<std::ptrdiff_t>(start + 3), s.end(), [](char c) { return std::isdigit(static_cast<unsigned char>(c)); });
    }

    // a debug name of this shape would collide with the names given to unnamed registers
    static bool IsGeneratedNameShaped(const std::string &s) { return IsAutoNameShaped(s) || IsParameterNameShaped(s); }

    // a lifted scope can outlive the source's, so a debug name a global also spells takes the same `_` as an automatic one
    std::string DebugLocalName(const std::string &s) const {
        // Debug names are attacker-controlled. A keyword or a name with spaces cannot be emitted as
        // a binding, so sanitize it instead of producing unparsable source.
        const std::string sanitized = IsIdentifier(s) ? s : Fission::SanitizeLuauIdentifier(s, "dbg");
        if (!IsGeneratedNameShaped(sanitized))
            return sanitized;
        std::string name = sanitized;
        while (globalAutoNameCollisions.contains(name))
            name = "_" + name;
        return std::string(kReservedNamePrefix) + name;
    }

    // an automatic name must not spell a reserved debug name, nor one of its shadow suffixes
    bool IsReservedName(const std::string &name) const {
        if (globalAutoNameCollisions.contains(name) || reservedDebugNames.contains(name))
            return true;
        const auto separator = name.find_last_of('_');
        return separator != std::string::npos && separator + 1 < name.size() && reservedDebugNames.contains(name.substr(0, separator)) &&
               std::all_of(name.begin() + static_cast<std::ptrdiff_t>(separator + 1), name.end(), [](char c) {
                   return std::isdigit(static_cast<unsigned char>(c));
               });
    }

    void SetGlobalName(int32_t reg, const std::string &name) { globalRegNames[reg] = name; }

    // Explicit names outrank automatic and parameter names for every register version.
    void SetReceiverName(int32_t reg, const std::string &name) { receiverNameOverrides[static_cast<uint8_t>(reg)] = name; }

    void SetVariableName(int32_t reg, int32_t version, const std::string &name) {
        const auto key = static_cast<uint8_t>(reg);
        const auto [it, inserted] = variableNames.try_emplace({key, version}, name);
        if (!inserted && it->second == name)
            return;
        if (!variableNameIndex || variableNameIndex->owner != this) {
            variableNameIndex = variableNameIndex ? std::make_shared<VariableNameIndex>(*variableNameIndex) : std::make_shared<VariableNameIndex>();
            variableNameIndex->owner = this;
        }
        if (!inserted) {
            variableNameIndex->Drop(it->second, key, variableNameIndex.use_count() > 1);
            it->second = name;
        }
        variableNameIndex->Add(name, key);
    }

    // Explicit names bypass outer-scope collision suffixing.
    std::string DisambiguateOwnName(const std::string &name) {
        if (nameSuffix.empty())
            return name;
        if (const auto renamed = disambiguatedByOriginal.find(name); renamed != disambiguatedByOriginal.end())
            return renamed->second;

        const auto occupied = [&](const std::string &candidate) {
            if (enclosingNames.contains(candidate) || disambiguatedNames.contains(candidate))
                return true;
            for (const auto &[idx, upName] : upvalueNameOverrides)
                if (upName == candidate)
                    return true;
            for (const auto &[idx, upName] : upvalueNames)
                if (upName == candidate)
                    return true;
            return false;
        };
        if (!occupied(name))
            return name;

        std::string suffixed = name + nameSuffix;
        for (size_t index = 2; occupied(suffixed); ++index)
            suffixed = std::format("{}{}_{}", name, nameSuffix, index);
        disambiguatedNames[suffixed] = name; // recorded so the lifter can note the rename
        disambiguatedByOriginal.emplace(name, suffixed);
        return suffixed;
    }

    std::string GetVarName(int32_t reg, int32_t version) {
        // Parent-forced receiver names apply to every version and bypass suffixing.
        if (!this->receiverNameOverrides.empty())
            if (auto it = this->receiverNameOverrides.find(static_cast<uint8_t>(reg)); it != this->receiverNameOverrides.end())
                return it->second;

        SSARef ref{static_cast<uint8_t>(reg), version};
        if (const auto name = this->ssaOverrides.find(ref); name != this->ssaOverrides.end())
            return name->second;

        if (const auto name = this->globalRegNames.find(reg); name != this->globalRegNames.end())
            return DisambiguateOwnName(name->second);

        if (const auto name = variableNames.find(ref); name != variableNames.end())
            return name->second;

        std::string base = std::format("v{}", reg);
        std::string name = DisambiguateOwnName(base);
        if (IsReservedName(name)) {
            const std::string collided = name;
            do {
                name = DisambiguateOwnName("_" + name);
            } while (IsReservedName(name));
            prefixedLocalRenames[name] = collided;
        }
        return name;
    }

    // Parent-provided LCT_UPVAL names survive PopulateNames.
    // a method that captures the receiver of the class around it names its own something else
    void SetUpvalueNameOverride(int32_t index, const std::string &name) {
        upvalueNameOverrides[index] = name;
        for (auto &[_, receiver] : receiverNameOverrides)
            if (receiver == name)
                receiver += nameSuffix;
    }
    std::string GetUpvalueName(int32_t index) {
        if (const auto name = upvalueNameOverrides.find(index); name != upvalueNameOverrides.end())
            return name->second;
        if (const auto name = upvalueNames.find(index); name != upvalueNames.end())
            return name->second;
        return std::format("uv_{}", index);
    }

    void ClearVersionName(int32_t reg, int32_t ver) { ssaOverrides.Erase({static_cast<uint8_t>(reg), ver}); }

    void PopulateNames() {
        auto lpDeserialized = this->lpLiftedFunction->lpDeserialized;
        this->upvalueNames.clear();
        this->ssaOverrides.Clear();
        this->variableNames.clear();
        this->variableNameIndex.reset();
        this->globalRegNames.clear();
        this->disambiguatedNames.clear();
        this->disambiguatedByOriginal.clear();
        this->prefixedLocalRenames.clear();

        // Cache auto-shaped globals once; PopulateNames can run once per closure reference.
        if (!this->globalCollisionsComputed) {
            this->globalCollisionsComputed = true;
            // a global read by a nested closure is in the lexical scope of this function's locals too
            std::function<void(const LiftedFunction &)> collect = [&](const LiftedFunction &function) {
                const auto &consts = function.lpDeserialized->constants;
                auto addIfShaped = [&](int kidx) {
                    if (kidx < 0 || static_cast<size_t>(kidx) >= consts.size())
                        return;
                    const auto &k = consts[static_cast<size_t>(kidx)];
                    if (k.kType != LUA_TSTRING)
                        return;
                    const auto &s = std::get<std::string>(k.constantData);
                    if (IsAutoNameShaped(s) || IsParameterNameShaped(s))
                        this->globalAutoNameCollisions.insert(s);
                };
                for (const auto &local : function.lpDeserialized->locvars)
                    if (IsIdentifier(local.varname) && IsGeneratedNameShaped(local.varname))
                        this->reservedDebugNames.insert(local.varname);
                for (const auto &upvalue : function.lpDeserialized->upvalueNames)
                    if (IsIdentifier(upvalue) && IsGeneratedNameShaped(upvalue))
                        this->reservedDebugNames.insert(upvalue);
                if (const auto &own = function.lpDeserialized->debugName; own && IsIdentifier(*own) && IsGeneratedNameShaped(*own))
                    this->reservedDebugNames.insert(*own);
                for (const auto &inst : function.instructions) {
                    if ((inst.operation == LiftedOperation::GETGLOBAL || inst.operation == LiftedOperation::SETGLOBAL) && inst.operands.size() >= 2)
                        addIfShaped(inst.operands[1].value.imm.k);
                    else if (inst.operation == LiftedOperation::GETIMPORT && inst.operands.size() >= 3)
                        addIfShaped(static_cast<int>(inst.operands[2].value.imm.u >> 20) & 1023); // id0 = import root
                }
                for (const auto &nested : function.subfunctions)
                    collect(nested);
            };
            collect(*this->lpLiftedFunction);
            std::unordered_set<std::string> spelled;
            for (const auto &name : this->reservedDebugNames)
                spelled.insert(RestoreReservedNames(DebugLocalName(name)));
            this->reservedDebugNames = std::move(spelled);
        }

        int32_t uIdx = 0;
        for (const auto &name : lpDeserialized->upvalueNames)
            this->upvalueNames[uIdx++] = DebugLocalName(name);

        if (uIdx != lpDeserialized->nups) {
            for (uint64_t i = uIdx; i < lpDeserialized->nups; i++) {
                this->upvalueNames[i] = std::format("uv_{}", i);
            }
        }

        for (size_t i = 0; i < lpDeserialized->numparams; i++) {
            // A parameter's debug local opens at the function entry and spans the whole body. Inlining a
            // callee pushes the callee's parameter locals onto the caller's stack with the register each
            // argument was evaluated into, and an unmodified local argument keeps the caller's register:
            // the callee's parameter then owns a debug local on the caller's register too. Locals are
            // serialized as their scope closes, so that inlined local precedes the caller's parameters.
            // Prefer the local that opens at pc 0 -- the parameter binding itself -- and, among those, the
            // widest range, so an inlined callee's parameter never stands in for the caller's parameter.
            const LuauLocalVar *debugLocal = nullptr;
            for (const auto &local : lpDeserialized->locvars) {
                if (local.reg != static_cast<int32_t>(i) || local.startpc != 0 || !IsIdentifier(local.varname))
                    continue;
                if (debugLocal == nullptr || local.endpc > debugLocal->endpc)
                    debugLocal = &local;
            }
            // tolerate bytecode that records the opening one instruction after the entry
            if (debugLocal == nullptr)
                for (const auto &local : lpDeserialized->locvars) {
                    if (local.reg != static_cast<int32_t>(i) || local.startpc > 1 || !IsIdentifier(local.varname))
                        continue;
                    if (debugLocal == nullptr || local.endpc > debugLocal->endpc)
                        debugLocal = &local;
                }
            std::string name = debugLocal != nullptr ? DebugLocalName(debugLocal->varname) : std::format("arg{}", i);
            while (debugLocal == nullptr && IsReservedName(name))
                name = "_" + name;
            this->SetGlobalName(i, name);
        }
    }

    SSAValueMap<std::vector<LiftedInstruction *>> users;

    // Parent-forced register names apply to every version, including method receivers.
    std::unordered_map<uint8_t, std::string> receiverNameOverrides{};

    // what the function making this closure decides about its names
    struct GivenNames {
        std::unordered_map<int32_t, std::string> upvalues;
        std::unordered_map<uint8_t, std::string> receivers;
        SharedNames enclosing;
        std::string suffix;
    };
    GivenNames Given() const { return {upvalueNameOverrides, receiverNameOverrides, enclosingNames, nameSuffix}; }
    void Give(const GivenNames &given) {
        upvalueNameOverrides = given.upvalues;
        receiverNameOverrides = given.receivers;
        enclosingNames = given.enclosing;
        nameSuffix = given.suffix;
        PopulateNames();
    }

    // Trailing defaults preserve existing positional aggregate initialization.
    std::unordered_set<std::string> globalAutoNameCollisions{};
    std::unordered_set<std::string> reservedDebugNames{};
    // (instruction index, register): the write that initializes a debug local opening later on every path
    std::set<std::pair<int32_t, int32_t>> debugLocalInitializers{};
    // (instruction index, register): the initializer of a local the bytecode type info annotates
    std::map<std::pair<int32_t, int32_t>, std::string> typedLocalInitializers{};
    std::unordered_map<std::string, std::string> prefixedLocalRenames{};
    // locals renamed after the debug name of the upvalue that captures them
    std::set<std::string> namesFromUpvalues{};
    bool globalCollisionsComputed{false}; // globalAutoNameCollisions is built once (immutable per function)
    std::unordered_map<std::string, std::string> disambiguatedByOriginal{};
    // built on first query, once SSA construction has settled `users`
    mutable std::optional<boost::unordered_flat_set<SSARef, std::hash<SSARef>>> phiConsumed{};
    // filled by IdentifyStructures alone, for the block list it leaves behind
    Fission::LoopTable loopTable{};
    // the analyzer laid its code out again
    bool relaid{false};
    // the first register RouteThroughSelector added; 0 when it added none
    uint8_t selectorsFrom{0};
    // the registers a dispatcher that is gone kept its state in
    std::bitset<256> dispatchStates{};
    // the stores of such a state that nothing reads
    [[nodiscard]] std::vector<int32_t> IdleStates() const;
    // the waiting lift whose names stand in the function now, if any
    int64_t givenAt{-1};
};

inline std::string BlockTypeToString(BlockType type) {
    switch (type) {
    case BlockType::Standard:
        return "Standard";
    case BlockType::IfHeader:
        return "IfHeader";
    case BlockType::LoopHeader:
        return "LoopHeader";
    case BlockType::LoopLatch:
        return "LoopLatch";
    case BlockType::Break:
        return "Break";
    case BlockType::Continue:
        return "Continue";
    case BlockType::Return:
        return "Return";
    case BlockType::Error:
        return "Error";
    case BlockType::Dead:
        return "Dead/Pruned/Optimized Away";
    default:
        return "Unknown";
    }
}

inline std::string BlockTerminatorToString(BlockTerminator term) {
    switch (term) {
    case BlockTerminator::Fallthrough:
        return "Fallthrough";
    case BlockTerminator::Unconditional:
        return "Unconditional";
    case BlockTerminator::Conditional:
        return "Conditional";
    case BlockTerminator::Return:
        return "Return";
    case BlockTerminator::Error:
        return "Error";
    default:
        return "Unknown";
    }
}

struct AppendedCopies;

namespace Fission {
    // For tests: how many shared blocks of each function are routed through a selector before it is lifted.
    inline int g_routesForced = 0;
} // namespace Fission

class ControlFlowAnalyzer {
    FissionDebugNotes *m_debugNotes = nullptr;
    std::string m_debugFunction;

    void SetDebugFunction(const LiftedFunction *function) {
        if (m_debugNotes && m_debugNotes->Enabled())
            m_debugFunction = std::format("F{} ({})", function->lpDeserialized ? static_cast<int>(function->lpDeserialized->bytecodeId) : -1, function->name);
    }

    template <typename... Args> void Explain(BasicBlock &block, std::format_string<Args...> format, Args &&...args) const {
        if (!m_debugNotes || !m_debugNotes->Enabled())
            return;
        m_debugNotes->AddBlock(FissionDebugStage::CFA, m_debugFunction, block.dwBlockId, block.analysisNotes, std::format(format, std::forward<Args>(args)...));
    }

    template <typename... Args> void ExplainDetail(BasicBlock &block, std::format_string<Args...> format, Args &&...args) const {
        if (m_debugNotes && m_debugNotes->Enabled())
            m_debugNotes->AddBlock(
                FissionDebugStage::CFA, m_debugFunction, block.dwBlockId, block.analysisNotes, std::format(format, std::forward<Args>(args)...), false
            );
    }
    bool IsTerminator(LiftedOperation operation);

    int32_t GetJumpOffset(const LiftedInstruction *lpInstruction);

    int32_t GetBlockIdAtInstruction(const LiftedInstruction *lpTargetInstruction, const std::map<LiftedInstruction *, int32_t> &leaderMap);

    void LinkBasicBlocks(std::vector<BasicBlock> &blocks);

    std::vector<BasicBlock> PartitionBlocks(LiftedFunction *lpLiftedFunction);

    AnalyzedFunction DetermineBasicBlocksInternal(LiftedFunction *lpLiftedFunction);

    bool ConvergeReturns(AnalyzedFunction &func);

    // Rewrites a branch whose two arms only load opposite booleans into one CONDVALUE.
    bool FoldConditionValues(AnalyzedFunction &func);

    // Inverts a branch whose fallthrough is a lone JUMP over its own target, and drops that JUMP.
    bool ThreadSkippedJumps(AnalyzedFunction &func);

    // Resolves a branch whose operands are constants computed in its own block into a JUMP or nothing. `threaded`
    // is set when a constant-state dispatcher was threaded past or folded, which a rerun can resolve further.
    bool FoldConstantBranches(AnalyzedFunction &func, bool &threaded);
    bool FoldConstantBranchesOnce(AnalyzedFunction &func, bool &threaded);
    // everything a fold or layout pass reads of one function, the stream and its debug info included
    [[nodiscard]] std::array<uint64_t, 4> FoldDigest(const LiftedFunction *lifted) const;
    // what each fold that changed nothing was given: asked the same again it finds nothing again
    boost::unordered_flat_set<std::array<uint64_t, 4>, boost::hash<std::array<uint64_t, 4>>> m_idleFolds;
    // state registers of each function a JUMP was threaded past a constant-state dispatcher in; only there do its tests
    // fold on the state's constants
    boost::unordered_flat_map<const LiftedFunction *, std::bitset<256>> m_dispatchStates;
    bool m_threadingAllowed = false;
    bool m_keepDispatchers = false;
    // functions whose threading was undone: a later pass over the same stream sees the undo's output, not the original
    boost::unordered_flat_set<const LiftedFunction *> m_threadingUndone;
    // functions with a test no source writes: one of constants made ahead of it, not of a literal beside it
    boost::unordered_flat_set<const LiftedFunction *> m_opaqueTests;
    // functions whose blocks were out of compiler order
    boost::unordered_flat_set<const LiftedFunction *> m_relaid;
    // functions with a numeric loop entered or ended where no `for` is
    boost::unordered_flat_set<const LiftedFunction *> m_oddCounters;
    // the register each function's inserted loop dispatchers keep their state in
    boost::unordered_flat_map<const LiftedFunction *, int32_t> m_entryStates;
    // registers a folded test read: what only fed such tests is junk, never a local the source wrote
    boost::unordered_flat_map<const LiftedFunction *, std::bitset<256>> m_foldedTests;
    // a JUMP was threaded past, or routed back through, a constant-state dispatcher in this decompile
    bool m_flattened = false;
    // a constant select inside an inlined body keeps its branch until inline recovery has aligned it with the callee
    bool m_deferInlineSelects = false, m_deferredInlineSelect = false;
    // the caller asked for more than the program's own shape
    bool m_optimizing = false;
    // every test that goes one way is decided, the program's own included
    bool m_settling = false;

    // Lays shuffled code back out in compiler order; true when the instruction stream was rewritten.
    bool NormalizeLayout(AnalyzedFunction &func, bool force = false);
    bool SplitStateBodies(AnalyzedFunction &func, const std::vector<std::pair<uint32_t, uint32_t>> &splits);
    bool SplitIrreducibleEntries(AnalyzedFunction &func);
    bool DispatchLoopEntries(
        AnalyzedFunction &func, const std::vector<uint8_t> &loop, const std::vector<uint32_t> &entries, int32_t size, AppendedCopies &copies,
        const std::vector<int32_t> &blockAt
    );
    static bool ConstantSelect(
        AnalyzedFunction &func, const BasicBlock &header, LiftedInstruction *&fallLoad, LiftedInstruction *&fallJump, LiftedInstruction *&takenLoad
    );

    void OptimiseGraphInternal(std::vector<BasicBlock> &blocks);

    void IdentifyStructuresInternal(AnalyzedFunction &func);
    // Sends conditional jumps back to a loop header, named by the blocks each goes between, over jumps of their own. False when that
    // is not proven to run the same. Leaves the block list behind the code.
    bool GiveJumpsBack(AnalyzedFunction &func, const std::vector<std::pair<uint32_t, uint32_t>> &edges);

    bool ClearDeadJumpsIntoStraightCode(AnalyzedFunction &func);
    // `c and false and x`: the constant term compiles to a jump past the rest, which stays emitted; restores it as a test
    bool ReviveConstantTerms(AnalyzedFunction &func);
    void PruneUnreachableBlocks(std::vector<BasicBlock> &blocks);

    void DetermineBasicBlocksInternalAdvanced(AnalyzedFunction &func);

  public:
    explicit ControlFlowAnalyzer(FissionDebugNotes *debugNotes = nullptr) : m_debugNotes(debugNotes) {}

    void SetDebugNotes(FissionDebugNotes *debugNotes) { m_debugNotes = debugNotes; }
    // keyed by function address, which a later decompile can reuse; a decompile that threw mid-threading leaves it allowed
    void ForgetDispatchStates() {
        m_dispatchStates.clear();
        m_idleFolds.clear();
        m_threadingUndone.clear();
        m_opaqueTests.clear();
        m_relaid.clear();
        m_oddCounters.clear();
        m_entryStates.clear();
        m_foldedTests.clear();
        m_threadingAllowed = false;
        m_flattened = false;
        m_deferInlineSelects = m_deferredInlineSelect = false;
    }

    void NoteDispatchStates(AnalyzedFunction &func) const;

    // the program carries a flattened state machine: junk around it is the obfuscator's, not the source's
    [[nodiscard]] bool Flattened() const { return m_flattened; }
    void SetOptimizing(bool optimizing) { m_optimizing = optimizing; }
    void SettleTests(bool settle) { m_settling = settle; }
    // leaves loops that dispatch on a state as they are
    void KeepDispatchers(bool keep) { m_keepDispatchers = keep; }
    bool Threaded() const { return !m_dispatchStates.empty(); }
    void DeferInlineSelects(bool defer) { m_deferInlineSelects = defer; }
    [[nodiscard]] bool TakeDeferredInlineSelect() { return std::exchange(m_deferredInlineSelect, false); }

    // operand holding a jump's relative offset and the bias GetJumpOffset adds to it
    static std::optional<std::pair<size_t, int32_t>> JumpOperand(LiftedOperation operation);

    AnalyzedFunction DetermineBasicBlocks(LiftedFunction *lpLiftedFunction);

    void OptimizeGraph(AnalyzedFunction &func);

    void PruneUnreachable(AnalyzedFunction &func);

    void IdentifyStructures(AnalyzedFunction &func);

    // Gives a block several paths share one way in: each path notes in a new register where it goes, all meet behind the code they
    // run through, and tests of that register go on from there. Leaves the structures identified; false when nothing changed.
    bool RouteThroughSelector(AnalyzedFunction &func, uint32_t shared);
};

// Whether a function made in `function` can store to what it takes from `reg` by reference, among the captures `counts` admits.
bool CaptureWritten(const LiftedFunction &function, uint8_t reg, const std::function<bool(const LiftedInstruction &)> &counts);

enum class GraphContent : uint8_t { IROnly, SSAOnly, Both };

class GraphVisualizer {
    static std::string EscapeHtml(const std::string &str);

    static std::string BlockTypeToString(BlockType type);

    static std::string OperationToString(LiftedOperation op);

    static std::string FormatOperand(const LiftedOperand &operand, bool isSsa);

    static std::string GenerateNodeHtml(const BasicBlock &block, const LiftedFunction *func, bool isSsa);

    static void GenerateFunctionGraph(std::stringstream &dot, const AnalyzedFunction &func, const std::string &funcPrefix, bool isSsa);

  public:
    static std::string GenerateDotGraph(const AnalyzedFunction &rootAnalysis, GraphContent contentMode);
};
