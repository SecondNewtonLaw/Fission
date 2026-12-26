//
// Created by Dottik on 10/12/2025.
//

#pragma once
#include "Analysis/LoopCondition.hpp"
#include "AbstractSyntaxTree/ASTNode.hpp"
#include "ControlFlowAnalyzer.hpp"
#include "DenominatorAnalysis.hpp"
#include "Deserializer.hpp"
#include "FissionDebugNotes.hpp"
#include "InlineCallRecovery.hpp"
#include "SafetyGuard.hpp"
#include "lua.h"

#include <algorithm>
#include <bitset>
#include <boost/container/small_vector.hpp>
#include <boost/unordered/unordered_flat_set.hpp>
#include <boost/unordered/unordered_node_map.hpp>
#include <compare>
#include <functional>
#include <limits>
#include <map>
#include <memory>
#include <array>
#include <optional>
#include <queue>
#include <set>
#include <span>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

struct ASTFunction {
    AnalyzedFunction *backingFunction = nullptr; // not owned by ASTFunction
    std::vector<std::shared_ptr<Statement>> statements;
};

class ControlFlowTask;

namespace Fission {
    class ChunkFacts;
}

// Everything ASTLifter knows about the function it is lifting; Lift starts each function from a fresh one.
// Blocks reachable from a start through id-increasing edges, expanded only up to the ids queried so far.
struct ForwardReach {
    // bit i marks block `base + i`; the walk only climbs, so nothing below the start is ever reached
    uint32_t base = 0;
    std::vector<uint64_t> reached;
    std::priority_queue<uint32_t, std::vector<uint32_t>, std::greater<>> frontier;

    explicit ForwardReach(uint32_t start) : base(start) {
        Mark(start);
        frontier.push(start);
    }
    ForwardReach() = default;

    // `expand(id, add)` calls `add` for each successor above `id` the walk may take.
    template <typename Expand> bool Contains(uint32_t target, Expand &&expand) {
        while (!frontier.empty() && frontier.top() <= target) {
            const uint32_t id = frontier.top();
            frontier.pop();
            expand(id, [&](uint32_t successor) {
                if (Mark(successor))
                    frontier.push(successor);
            });
        }
        if (target < base)
            return false;
        const size_t offset = target - base;
        return offset / 64 < reached.size() && (reached[offset / 64] >> (offset % 64) & 1) != 0;
    }

  private:
    bool Mark(uint32_t id) {
        const size_t offset = id - base;
        if (offset / 64 >= reached.size())
            reached.resize(offset / 64 + 1);
        const uint64_t bit = uint64_t{1} << (offset % 64);
        if (reached[offset / 64] & bit)
            return false;
        reached[offset / 64] |= bit;
        return true;
    }
};

// per instruction, the SSA values it defines; a map's find/end/contains over a dense index of the function's instructions
class DefinitionsByInstruction {
  public:
    struct Entry {
        const LiftedInstruction *first = nullptr;
        std::vector<SSARef> second;
    };

    void Index(const std::vector<LiftedInstruction> &instructions) {
        m_begin = reinterpret_cast<std::uintptr_t>(instructions.data());
        m_count = instructions.size();
        m_entries.assign(m_count, {});
        m_outside.clear();
    }
    Entry &operator[](const LiftedInstruction *inst) {
        if (const auto at = Slot(inst); at < m_count) {
            m_entries[at].first = inst;
            return m_entries[at];
        }
        auto &entry = m_outside[inst];
        entry.first = inst;
        return entry;
    }
    [[nodiscard]] const Entry *find(const LiftedInstruction *inst) const {
        if (const auto at = Slot(inst); at < m_count)
            return m_entries[at].second.empty() ? nullptr : &m_entries[at];
        const auto found = m_outside.find(inst);
        return found == m_outside.end() ? nullptr : &found->second;
    }
    [[nodiscard]] static const Entry *end() { return nullptr; }
    [[nodiscard]] bool contains(const LiftedInstruction *inst) const { return find(inst) != nullptr; }
    [[nodiscard]] const std::vector<SSARef> &at(const LiftedInstruction *inst) const {
        if (const auto *entry = find(inst))
            return entry->second;
        throw std::out_of_range("DefinitionsByInstruction::at");
    }

  private:
    [[nodiscard]] size_t Slot(const LiftedInstruction *inst) const {
        const auto address = reinterpret_cast<std::uintptr_t>(inst);
        if (address < m_begin)
            return m_count;
        const auto offset = address - m_begin;
        return offset % sizeof(LiftedInstruction) == 0 ? (std::min)(offset / sizeof(LiftedInstruction), m_count) : m_count;
    }
    std::uintptr_t m_begin = 0;
    size_t m_count = 0;
    std::vector<Entry> m_entries;
    boost::unordered_flat_map<const LiftedInstruction *, Entry> m_outside;
};

// the slot of an instruction of the indexed function; any other pointer has none
class InstructionSlots {
  public:
    void Index(const std::vector<LiftedInstruction> &instructions) {
        m_begin = reinterpret_cast<std::uintptr_t>(instructions.data());
        m_count = instructions.size();
    }
    [[nodiscard]] size_t Count() const { return m_count; }
    [[nodiscard]] size_t Slot(const LiftedInstruction *inst) const {
        const auto address = reinterpret_cast<std::uintptr_t>(inst);
        if (address < m_begin)
            return m_count;
        const auto offset = address - m_begin;
        return offset % sizeof(LiftedInstruction) == 0 ? (std::min)(offset / sizeof(LiftedInstruction), m_count) : m_count;
    }

  private:
    std::uintptr_t m_begin = 0;
    size_t m_count = 0;
};

// a map keyed by instruction: a dense slot per instruction of the indexed function, other keys in a side map
template <typename T> class InstructionMap {
  public:
    struct Entry {
        T second{};
    };

    // only while empty: entries are never carried over
    void Index(const std::vector<LiftedInstruction> &instructions) {
        m_slots.Index(instructions);
        m_entries.assign(m_slots.Count(), {});
        m_present.assign(m_slots.Count(), 0);
    }
    T &operator[](const LiftedInstruction *inst) {
        if (const auto at = m_slots.Slot(inst); at < m_slots.Count()) {
            m_size += !m_present[at];
            m_present[at] = 1;
            return m_entries[at].second;
        }
        const auto [entry, inserted] = m_outside.try_emplace(inst);
        m_size += inserted;
        return entry->second.second;
    }
    void emplace(const LiftedInstruction *inst, T value) {
        if (!contains(inst))
            (*this)[inst] = std::move(value);
    }
    [[nodiscard]] const Entry *find(const LiftedInstruction *inst) const {
        if (const auto at = m_slots.Slot(inst); at < m_slots.Count())
            return m_present[at] ? &m_entries[at] : nullptr;
        const auto found = m_outside.find(inst);
        return found == m_outside.end() ? nullptr : &found->second;
    }
    [[nodiscard]] static const Entry *end() { return nullptr; }
    [[nodiscard]] bool contains(const LiftedInstruction *inst) const { return find(inst) != nullptr; }
    [[nodiscard]] bool empty() const { return m_size == 0; }
    void reserve(size_t) {}
    void erase(const LiftedInstruction *inst) {
        if (const auto at = m_slots.Slot(inst); at < m_slots.Count()) {
            m_size -= m_present[at];
            m_present[at] = 0;
        } else {
            m_size -= m_outside.erase(inst);
        }
    }
    void clear() {
        if (m_size == 0)
            return;
        std::ranges::fill(m_present, 0);
        m_outside.clear();
        m_size = 0;
    }

  private:
    InstructionSlots m_slots;
    std::vector<Entry> m_entries;
    std::vector<uint8_t> m_present;
    boost::unordered_flat_map<const LiftedInstruction *, Entry> m_outside;
    size_t m_size = 0;
};

// a set of instructions, dense over the indexed function like InstructionMap
class InstructionSet {
  public:
    // only while empty: members are never carried over
    void Index(const std::vector<LiftedInstruction> &instructions) {
        m_slots.Index(instructions);
        m_present.assign(m_slots.Count(), 0);
    }
    void insert(const LiftedInstruction *inst) {
        if (const auto at = m_slots.Slot(inst); at < m_slots.Count()) {
            m_size += !m_present[at];
            m_present[at] = 1;
        } else if (m_outside.insert(inst).second)
            ++m_size;
    }
    template <typename Iterator> void insert(Iterator first, Iterator last) {
        for (; first != last; ++first)
            insert(*first);
    }
    void erase(const LiftedInstruction *inst) {
        if (const auto at = m_slots.Slot(inst); at < m_slots.Count()) {
            m_size -= m_present[at];
            m_present[at] = 0;
        } else
            m_size -= m_outside.erase(inst);
    }
    [[nodiscard]] bool contains(const LiftedInstruction *inst) const {
        if (const auto at = m_slots.Slot(inst); at < m_slots.Count())
            return m_present[at] != 0;
        return m_outside.contains(inst);
    }
    void clear() {
        if (m_size == 0)
            return;
        std::ranges::fill(m_present, 0);
        m_outside.clear();
        m_size = 0;
    }

  private:
    InstructionSlots m_slots;
    std::vector<uint8_t> m_present;
    boost::unordered_flat_set<const LiftedInstruction *> m_outside;
    size_t m_size = 0;
};

struct ASTLifterFunctionState {
    bool m_hasClasses = false;
    boost::unordered_flat_set<int32_t> m_definedRegisters;
    std::unordered_set<std::string> m_globalNames;
    // builtin ids some FASTCALL in this function or its children invokes
    std::unordered_set<int32_t> m_fastcalledBuiltins;
    boost::unordered_flat_set<SSARef, std::hash<SSARef>> m_pinnedRegisters;
    // Captured-register declarations must remain before their closures.
    boost::unordered_flat_set<int32_t> m_capturedRegisters;
    // SSA values of locals a closure captures by reference; any call may write them.
    boost::unordered_flat_set<SSARef, std::hash<SSARef>> m_referenceCapturedValues;
    // per register, the first by-reference capture: no closure can write the cell before it
    boost::unordered_flat_map<uint8_t, int32_t> m_firstReferenceCapture;
    // by register, where closures take it by reference, and the blocks past that
    std::map<uint8_t, std::vector<int32_t>> m_referenceCaptures;
    std::map<uint8_t, std::vector<uint8_t>> m_pastCapture;
    // The versions that define a by-reference captured cell (the capture and the phi inputs feeding it).
    boost::unordered_flat_set<SSARef, std::hash<SSARef>> m_referenceCaptureStarts;
    // SSA values a closure captures by copy; Luau copies only a local never written after its declaration.
    boost::unordered_flat_set<SSARef, std::hash<SSARef>> m_valueCapturedValues;
    // Registers some instruction writes below a register it reads (see AssignedLocal).
    boost::unordered_flat_set<int32_t> m_assignedRegisters;
    // This function's dominator tree, built on first use.
    std::optional<std::map<int32_t, DominatorInfo>> m_dominators;
    // Preorder entry/exit of each block in the dominator tree (-1 when unreached), and the block owning each phi.
    std::vector<std::pair<int32_t, int32_t>> m_dominatorIntervals;
    int32_t m_dominatorEpoch = 0;
    boost::unordered_flat_map<const LiftedInstruction *, int32_t> m_phiBlocks;
    // Ascending SSA versions of each register defined per block, keyed (reg << 32 | block), and each block's idom.
    boost::unordered_flat_map<uint64_t, std::vector<int32_t>> m_versionsByRegBlock;
    std::vector<int32_t> m_idoms;
    // Blocks reachable forward from a merge candidate, per candidate.
    std::unordered_map<uint32_t, ForwardReach> m_forwardReach;
    // keys of the function's `users` map per register; rebuilt when the map gains keys
    boost::unordered_flat_map<uint8_t, std::vector<SSARef>> m_userRefsByRegister;
    const void *m_userRefsFunction = nullptr;
    size_t m_userRefsIndexed = 0;
    // per version: its latest user and whether a PHI reads it; `count` detects a grown user list
    struct UserSpan {
        size_t count = 0;
        int32_t lastIndex = 0;
        bool phi = false;
    };
    boost::unordered_flat_map<SSARef, UserSpan, std::hash<SSARef>> m_userSpans;
    const UserSpan &UserSpanOf(const SSARef &ref, const std::vector<LiftedInstruction *> &users) {
        auto &span = m_userSpans[ref];
        if (span.count != users.size() || users.empty()) {
            span = {users.size(), std::numeric_limits<int32_t>::min(), false};
            for (const auto *user : users) {
                // a merge nothing reads joins nothing
                if (user->operation == LiftedOperation::PHI && !m_livePhis.contains(user))
                    continue;
                span.lastIndex = (std::max)(span.lastIndex, user->instructionIndex);
                span.phi = span.phi || user->operation == LiftedOperation::PHI;
            }
        }
        return span;
    }
    // per register: its user-map versions ascending, what the versions up to each one hold between them, and the
    // position at which each defining block (-1 for none) and each loop around one first appears
    struct OlderValues {
        struct Prefix {
            int32_t lastIndex = std::numeric_limits<int32_t>::min();
            int32_t lastMerge = -1; // where the lowest live merge of one is laid out
            bool phi = false, read = false, captured = false, referenceCaptured = false, forPrep = false;
        };
        std::vector<int32_t> versions;
        std::vector<Prefix> prefix;
        std::vector<std::pair<size_t, int32_t>> blocks;
        std::vector<std::pair<size_t, uint32_t>> loops;
        // loops that a value written inside is read after
        std::vector<uint32_t> outlived;
        // how many leading `blocks` are defined blocks inside the first one's loop nest
        size_t uniformBlocks = 0;
    };
    boost::unordered_flat_map<uint8_t, OlderValues> m_olderValues;
    // Registers declared ahead of a loop whose break arms first write them; their first version assigns.
    boost::unordered_flat_set<int32_t> m_hoistedRegisters;
    // per register, the older versions OlderLocalEncloses found carrying a local and how far that scan is settled
    struct OlderLocals {
        std::vector<std::pair<int32_t, int32_t>> carriers; // version, defining block
        int32_t settled = 1;
        // the dominator-tree positions the carriers' blocks cover, each by the first carrier covering it: start -> (end, version);
        // and the first carrier with no block
        std::map<int32_t, std::pair<int32_t, int32_t>> covered;
        int32_t unrooted = std::numeric_limits<int32_t>::max();
        size_t coveredCarriers = 0;
        int32_t coveredEpoch = -1;
    };
    boost::unordered_flat_map<uint8_t, OlderLocals> m_olderLocals;
    const void *m_olderLocalsOf = nullptr;
    // per hash-free NEWTABLE, whether its length window can hold an interior hole
    boost::unordered_flat_map<const LiftedInstruction *, bool> m_tableHoles;
    const void *m_tableHolesOf = nullptr;
    // ClosesBeforeReturn's flood, per (return block, capture block)
    mutable boost::unordered_flat_map<std::pair<int32_t, int32_t>, bool> m_closesBeforeReturn;
    mutable const void *m_closesBeforeReturnOf = nullptr;
    // per loop: first and last instruction index and the earliest exit head
    mutable std::vector<std::optional<std::tuple<int32_t, int32_t, int32_t>>> m_loopSpans;
    mutable const void *m_loopSpansOf = nullptr;
    struct RecordedLocal {
        // `latestEnd`: of this one and those opened before it
        int32_t start, latestEnd;
    };
    mutable std::array<std::vector<RecordedLocal>, 256> m_localsByReg;
    mutable const void *m_localsByRegOf = nullptr;
    // per SSA value, the blocks whose phis merge it, ascending
    boost::unordered_flat_map<SSARef, std::vector<int32_t>, std::hash<SSARef>> m_phiMergeBlocks;
    const void *m_phiMergeBlocksOf = nullptr;
    // every phi of the function, in block then phi order
    struct PhiIndex {
        boost::unordered_flat_map<uint8_t, std::vector<std::pair<uint32_t, const LiftedInstruction *>>> byOutput; // with its block
        boost::unordered_flat_map<SSARef, std::vector<const LiftedInstruction *>, std::hash<SSARef>> byInput;     // each phi once per input
        boost::unordered_flat_map<const LiftedInstruction *, uint32_t> blockOf;
    };
    PhiIndex m_phiIndex;
    const void *m_phiIndexOf = nullptr;
    // per register the values its live merges join, by where in the dominator tree each is made, over a tree of the
    // first and last place one of them is joined
    struct MergeSpans {
        std::vector<int32_t> made;
        std::vector<std::pair<int32_t, int32_t>> joined;
    };
    boost::unordered_flat_map<uint8_t, MergeSpans> m_mergeSpans;
    const void *m_mergeSpansOf = nullptr;
    // ValueReader per SSA value; `users` lists are settled once lifting starts
    mutable boost::unordered_flat_map<SSARef, const LiftedInstruction *, std::hash<SSARef>> m_valueReaders;
    mutable const void *m_valueReadersOf = nullptr;
    // RegisterHeldAfterUse over the suffix a query scans, per instruction: a blocking step, the transfer that ends the
    // walk, and the highest register defined through it; and the instructions defining each register
    mutable std::vector<uint8_t> m_emHeldBlocker;
    mutable std::vector<int32_t> m_emHeldEnd;
    mutable std::vector<int32_t> m_emHeldMaxDef;
    mutable std::array<std::vector<int32_t>, 256> m_emDefInstructions;
    mutable const void *m_emHeldOf = nullptr;
    // the registers an unread nil load declares a bare local in
    std::bitset<256> m_nilDeclared;
    // per register, the instructions reading it into a register above it
    std::array<std::vector<int32_t>, 256> m_temporaryReaders;
    const void *m_registerWitnessesOf = nullptr;
    // ClassifyRegisterWrite: the blocks from which control reaches the code after `m_rejoinsOf` around it
    std::vector<bool> m_rejoins;
    int32_t m_rejoinsOf = -1;
    // ReachingDefinition: the registers each block defines, so a chain step past a block defining none skips its lookup
    std::vector<std::bitset<256>> m_emBlockDefines;
    // ReachingDefinition: per register, the nearest defining block up each block's dominator chain and preorder for building it
    std::array<std::vector<int32_t>, 256> m_reachNearest;
    std::vector<int32_t> m_reachDomOrder;
    // Writes to a by-reference captured local after its capture; without debug locals they reassign that local.
    boost::unordered_flat_set<SSARef, std::hash<SSARef>> m_capturedVariableWrites;
    // the values each by-reference captured cell holds in turn, and the cell of each
    std::vector<std::vector<SSARef>> m_capturedCells;
    boost::unordered_flat_map<SSARef, int32_t, std::hash<SSARef>> m_cellOf;
    // `target op= rhs`: a store writing back, through the load's own register, an arithmetic op on that load.
    struct CompoundAssignment {
        const LiftedInstruction *operation;
        // the load, the op and target temporaries, all rendered by the compound statement
        std::vector<const LiftedInstruction *> inlined;
    };
    std::unordered_map<const LiftedInstruction *, CompoundAssignment> m_compoundAssignments;
    // a store that `a, b = x, y` compiled to: the first of them, its place among them, and which operands have registers of the list's own
    struct ListStore {
        int32_t first;
        uint16_t index, count;
        bool ownValue, ownTable, ownKey, byLine;
    };
    boost::unordered_flat_map<int32_t, ListStore> m_listStores;
    InstructionSet m_compoundInlined;

    // Per instruction index: what lifting has rendered of it so far. Copied whole to undo a speculative lift.
    class EmissionLedger {
        enum : uint8_t { kEmitted = 1, kPrelift = 2, kInlineConsumed = 4, kFoldConsumed = 8 };
        std::vector<uint8_t> m_flags;
        bool Test(int32_t index, uint8_t flag) const { return index >= 0 && static_cast<size_t>(index) < m_flags.size() && (m_flags[index] & flag); }
        void Set(int32_t index, uint8_t flag) {
            if (index < 0)
                return;
            if (static_cast<size_t>(index) >= m_flags.size())
                m_flags.resize(index + 1, 0);
            m_flags[index] |= flag;
        }

      public:
        bool Emitted(int32_t index) const { return Test(index, kEmitted); }
        void MarkEmitted(int32_t index) { Set(index, kEmitted); }
        // A re-lift may render the instruction again, unless a pre-pass folded it into a later construct (a generic-for's iterator call).
        void Reopen(int32_t index) {
            if (!Test(index, kPrelift) && index >= 0 && static_cast<size_t>(index) < m_flags.size())
                m_flags[index] &= ~kEmitted;
        }
        // Rendered by a walk, so that another walk leaves it out.
        bool Spent(int32_t index) const { return Test(index, kEmitted) && !Test(index, kPrelift | kFoldConsumed); }
        // Everything emitted so far was folded by the pre-passes.
        void FreezePrelift() {
            for (auto &flags : m_flags)
                if (flags & kEmitted)
                    flags |= kPrelift;
        }
        // Rendered inside another expression; tail duplication must re-inline a pure read that never emitted a declaration.
        bool InlineConsumed(int32_t index) const { return Test(index, kInlineConsumed); }
        void MarkInlineConsumed(int32_t index) { Set(index, kEmitted | kInlineConsumed); }
        // Rendered inside a folded constructor; force-materialized headers must not emit it again.
        bool FoldConsumed(int32_t index) const { return Test(index, kFoldConsumed); }
        void MarkFoldConsumed(int32_t index) { Set(index, kFoldConsumed); }
    };
    EmissionLedger m_emission;
    // blocks whose statements a walk rendered and none has reopened since
    boost::unordered_flat_set<uint32_t> m_renderedBlocks;

    boost::unordered_flat_set<SSARef, std::hash<SSARef>> m_phiConsumers;

    // Keep cross-block effects and forward-dependent constructors at their original execution site.
    boost::unordered_flat_set<const LiftedInstruction *> m_forcedMaterialization;
    // defs whose register the bytecode kept allocated past their only read
    boost::unordered_flat_set<const LiftedInstruction *> m_heldRegisterDefs;
    // values nothing reads: the compiler only leaves those for a source `local`, which must survive dead-local passes
    boost::unordered_flat_set<const LiftedInstruction *> m_unreadValueDefs;
    boost::unordered_flat_set<const LiftedInstruction *> m_loopBoundInlined;
    const void *m_prefixMaxLineOwner = nullptr;
    std::vector<int32_t> m_prefixMaxLine;

    // Repeat conditions consume terminator-only definitions exactly once.
    boost::unordered_flat_set<const LiftedInstruction *> m_deferToConditionInline;

    // Single-use call-argument closures, keyed by SSA reference.
    std::unordered_map<SSARef, std::shared_ptr<FunctionDeclarationNode>> m_inlineableClosures;
    // Closures already rendered at their use site; a duplicated lift of the same block clones the
    // parked node instead of emitting an unbound name.
    std::unordered_map<SSARef, std::shared_ptr<FunctionDeclarationNode>> m_renderedInlineClosures;
    // A constructor block walked again reuses its first literal instead of re-reading consumed element defs.
    struct RenderedTable {
        std::shared_ptr<TableLiteralNode> literal;
        std::vector<int32_t> stores;
    };
    std::unordered_map<const LiftedInstruction *, RenderedTable> m_renderedTables;
    struct SharedClosure {
        size_t count = 0;
        bool sameCaptures = true;
        std::vector<std::tuple<int32_t, int32_t, int32_t>> captures;
        std::string name;
        std::shared_ptr<FunctionDeclarationNode> declaration;
    };
    std::unordered_map<int32_t, SharedClosure> m_sharedClosures;
    // Constructor fields holding a closure lifted after the constructor; its handler fills them in place.
    std::unordered_map<SSARef, std::vector<std::shared_ptr<FunctionDeclarationNode>>> m_closureSlots;

    // Class declarations collect following NEWCLASSMEMBER operations by SSA reference.
    std::unordered_map<SSARef, std::shared_ptr<ClassDeclarationNode>> m_pendingClasses;

    // Definitions mid-lift; revisiting one means the def graph is cyclic.
    boost::unordered_flat_set<const LiftedInstruction *> m_liftingDefs;

    // Cap shared-arm re-lifts before memory exhaustion. A shared tail is deep-copied once per
    // nesting level, so the cost doubles per level; bound the copied nodes, not the block visits.
    static constexpr std::size_t kMaxPureRegionBlocks = 32;
    std::size_t m_clonedNodes = 0;
    std::size_t m_cloneNodeBudget = 0;
    // what of that each shared block cost
    boost::unordered_flat_map<uint32_t, std::size_t> m_copiedAt;

    // what a control-flow query reads besides the blocks it is asked about; an answer holds only in the context it was worked out in
    struct CfContext {
        uint32_t openLoop = 0;
        uint32_t loopExit = 0;
        uint32_t epoch = 0;
        bool loopJumpsExit = false;
        auto operator<=>(const CfContext &) const = default;
    };
    // (branchA, branchB) -> what FindMergeBlock answered
    std::map<std::tuple<uint32_t, uint32_t, CfContext>, int32_t> m_mergeCache;
    // FindMergeBlock: whether a return block is entered by a JUMP, with the predecessor count it was read at
    boost::unordered_flat_map<uint32_t, std::pair<size_t, bool>> m_returnEnteredByJump;
    // the tree of immediate post-dominators, indexed by block: parent (-1 at a root) and depth below its root
    std::vector<int32_t> m_postDominatorParent;
    std::vector<uint32_t> m_postDominatorDepth;
    bool m_postDominatorsBuilt = false;
    // Control-flow queries below read `bType`, the loop links and the block layout; the loop paths and
    // foreign-latch scopes edit them in place, so every such edit bumps this epoch and retires the caches.
    uint32_t m_cfGraphEpoch = 0;
    // FindMergeBlock's postDominates, keyed (m << 32 | x)
    struct CfPostDominates {
        CfContext context;
        bool value = false;
    };
    boost::unordered_flat_map<uint64_t, CfPostDominates> m_cfPostDominates;
    // per x: a path from x to an exit or a back-edge above x, which fails postDominates(m, x) for every m off it
    struct CfPostDominatesWitness {
        CfContext context;
        boost::unordered_flat_set<uint32_t> path;
    };
    boost::unordered_flat_map<uint32_t, CfPostDominatesWitness> m_cfPostDominatesWitness;
    // per x: a path from x on, whose last block is `end`; it fails every m off it that leads to `end`
    struct CfJoinWitness {
        CfContext context;
        uint32_t end = static_cast<uint32_t>(-1);
        boost::unordered_flat_set<uint32_t> path;
    };
    boost::unordered_flat_map<uint32_t, CfJoinWitness> m_cfJoinWitness;
    // postDominates' walk for one m, folded bottom-up per block; a block's entry is current when its stamp is the generation's
    struct CfMergeWalk {
        struct Summary {
            uint32_t lowestBack = std::numeric_limits<uint32_t>::max();
            bool joins = false;      // some block reaches m's own continuation
            bool belowJoins = false; // ... other than the block itself
            bool deadEnd = false;
            bool endJoins = false;
            bool reached = false;
            bool leaves = false;
        };
        const void *blocks = nullptr;
        uint32_t m = 0;
        CfContext context;
        uint32_t generation = 0;
        uint64_t lastUse = 0;
        size_t walked = 0;
        std::vector<uint32_t> stamps;
        std::vector<Summary> summaries;
        std::vector<std::pair<uint32_t, size_t>> stack;
    } m_cfMergeWalk;
    // Fold state for merge targets queried repeatedly; least-recently-used slots are reused.
    std::array<CfMergeWalk, 4> m_cfMergeWalkCache;
    boost::unordered_flat_map<uint32_t, uint8_t> m_cfMergeWalkUses;
    uint64_t m_cfMergeWalkClock = 0;
    // what a walk from a block meets with no merge to stop at: its lowest back-edge target, a dead end, a region exit
    struct CfRegionExits {
        CfContext context;
        uint32_t lowestBack = 0;
        bool deadEnd = false;
        bool leaves = false;
    };
    boost::unordered_flat_map<uint32_t, CfRegionExits> m_cfRegionExits;
    // flood block -> the block it was entered from, stamped per query
    std::vector<uint32_t> m_cfFloodMarks;
    std::vector<uint32_t> m_cfFloodParents;
    uint32_t m_cfFloodGeneration = 0;
    // CanReach's visited blocks: a block is visited when its mark equals the query's stamp
    std::vector<uint32_t> m_cfReachMarks;
    uint32_t m_cfReachStamp = 0;
    // per block, how many edges jump from above it to it or below; none means nothing above can reach it
    std::vector<uint32_t> m_cfBackCover;
    const void *m_cfBackCoverBlocks = nullptr;
    std::vector<std::pair<uint32_t, uint32_t>> m_cfFloodStack;
    // a set of blocks, emptied by moving on to the next stamp
    struct BlockMarks {
        std::vector<uint32_t> stamps;
        uint32_t stamp = 0;
        void Clear(size_t blocks) {
            if (stamps.size() != blocks || ++stamp == 0) {
                stamps.assign(blocks, 0);
                stamp = 1;
            }
        }
        bool Insert(uint32_t id) { return std::exchange(stamps[id], stamp) != stamp; }
        [[nodiscard]] bool Contains(uint32_t id) const { return id < stamps.size() && stamps[id] == stamp; }
    };
    // JoinOfArms: what runs from an arm without passing a join, and what the join goes on to
    BlockMarks m_cfAround, m_cfAfter;
    // FindMergeBlock: shared `return` blocks, `sharedReturn` is a scan over the block's instructions
    boost::unordered_flat_map<uint32_t, std::pair<uint32_t, bool>> m_cfSharedReturns;
    // LiftControlFlow's blockHasEffect, with the epoch and definitionMap size it was read at
    struct CfBlockEffect {
        size_t definitions = 0;
        uint32_t epoch = 0;
        bool effect = false;
    };
    boost::unordered_flat_map<uint32_t, CfBlockEffect> m_cfBlockEffects;
    // DetectOrChain's structure from a `build == false` probe, consumed by the matching `build` call
    struct CfChainShape {
        bool pending = false;
        uint32_t headerId = 0;
        uint32_t body = 0;
        uint32_t elseIdx = 0;
        std::vector<std::pair<uint32_t, bool>> links; // block, inverted
        std::vector<uint32_t> chainBlocks;
    };
    CfChainShape m_cfChainShape;
    // MustMaterialize: whether a value has a by-value or by-reference capture among its users, with the user count it was read at
    boost::unordered_flat_map<SSARef, std::pair<size_t, bool>, std::hash<SSARef>> m_capturedByUser;
    // DetectOrChain's last rejected run, so a walk starting at a later link of it is answered without re-walking
    struct RejectedChainWalk {
        size_t blockCount = 0;
        uint32_t epoch = 0;
        uint32_t body = 0;
        uint32_t elseIdx = 0;
        bool complete = false, invertedFinal = false, truthyFinal = false;
        boost::unordered_flat_map<uint32_t, uint32_t> position;
        // lowest link position among the predecessors of every later link, from each position on
        std::vector<uint32_t> lowestPredecessorAfter;
    } m_rejectedChainWalk;
    struct EffectPath {
        bool complete = false;
        bool loopsAroundUse = false;
        std::vector<uint32_t> blocks;
    };
    std::map<std::pair<int32_t, int32_t>, EffectPath> m_effectPaths;

    // Reverse definition map keeps ShouldInline lookup constant-time.
    DefinitionsByInstruction m_defsByInstruction;
    std::vector<int32_t> m_nextDefinitionInstruction;


    // Branches to the innermost loop exit become break statements.
    std::vector<uint32_t> m_loopExitStack;
    // the loops of loopTable.loops being lifted, outermost first
    std::vector<uint32_t> m_openLoops;
    // the header a walk starts a pass of the innermost open loop at, until that walk takes it
    uint32_t m_enteredHeader = UINT32_MAX;
    // a way out of several loops at once, taken inside the loops past `level` of m_openLoops
    struct LoopLeave {
        uint32_t target = 0;
        size_t level = 0;
        bool continues = false;
        std::string flag;
    };
    std::vector<LoopLeave> m_leaves;
    std::vector<std::pair<uint32_t, std::string>> m_earlyForExits;
    // Blocks whose lifting is still in progress up the call chain; a shared tail must not re-enter them.
    std::vector<uint32_t> m_liftingBlocks;
    std::vector<uint32_t> m_liftingCount;
    // MustMaterialize: the old-value chain walk's worklist and its per-instruction visit stamps
    std::vector<const LiftedInstruction *> m_oldValueChain;
    std::vector<uint32_t> m_oldValueSeen;
    uint32_t m_oldValueStamp = 0;
    bool IsLifting(uint32_t id) const { return id < m_liftingCount.size() && m_liftingCount[id] != 0; }
    // Phi outputs of a condition's value term, read as the term's rebuilt expression while the condition is lifted.
    boost::unordered_flat_map<SSARef, std::shared_ptr<Expression>, std::hash<SSARef>> m_valueTermOverrides;

    // ShouldInline inputs remain fixed during a function lift.
    InstructionMap<bool> m_shouldInlineMemo;
    InstructionMap<uint8_t> m_inlineBinaryDepth;
    InstructionMap<bool> m_constructorElementMemo;
    // which blocks the function's entry reaches, for the function it was worked out for
    std::vector<uint8_t> m_entryReachable;
    const AnalyzedFunction *m_entryReachableOf = nullptr;
    mutable const std::pair<int32_t, uint8_t> *m_closesCheckedAt = nullptr;
    mutable size_t m_closesCheckedSize = 0;
    mutable bool m_closesSorted = false;
    // every proto below some child of m_nestedProtosOf, never a direct child unless also reached deeper
    boost::unordered_flat_set<const DeserializedFunction *> m_nestedProtos;
    const DeserializedFunction *m_nestedProtosOf = nullptr;
    boost::unordered_flat_map<const LiftedInstruction *, boost::unordered_flat_set<int32_t>> m_unrolledStoreLines;
    InstructionSet m_shouldInlineActive;
    // the decisions being made, outermost first: one asked about again before it is made reads as kept, and what is decided
    // meanwhile stands only if it would be decided the same once the answer is known
    struct OpenDecision {
        const LiftedInstruction *instruction;
        // the outermost open decision this one has taken for kept
        size_t rests;
        size_t tentativeFrom;
        bool takenForKept = false;
    };
    std::vector<OpenDecision> m_openDecisions;
    std::vector<const LiftedInstruction *> m_tentativeDecisions;
    std::vector<const LiftedInstruction *> *m_decisionLog = nullptr;
    size_t m_revisedDecisions = 0;
    // nesting of ShouldInline's worklists; past a small depth a nested query reports its dependency
    // instead of recursing, so a long SSA chain cannot exhaust the native stack
    uint32_t m_inlineResolveDepth = 0;
    struct ValueReads {
        // `at`: the instruction that reads it, which for a constructor's member is the store
        struct Read {
            LiftedOperand operand;
            int32_t at;
        };
        boost::container::small_vector<Read, 8> registers;
        size_t directRegisters = 0;
        bool capturedLocal = false;
        // a captured local something may still write
        bool sharedCell = false;
        bool incomplete = false;
        boost::unordered_flat_set<int32_t> globals, upvalues;
    };
    boost::unordered_node_map<const LiftedInstruction *, ValueReads> m_valueReads;
    // CollectReads never re-enters these traversal buffers.
    std::vector<std::pair<const LiftedInstruction *, bool>> m_valueReadPending;
    std::vector<ValueReads::Read> m_valueReadInputs;
    boost::unordered_flat_set<const LiftedInstruction *> m_valueReadSeen;
    // the registers closures share by reference, and where each constructor is first read by anything but its own stores
    std::optional<std::bitset<256>> m_sharedCells;
    boost::unordered_flat_map<const LiftedInstruction *, int32_t> m_tableEscapes;
    // the variables closures capture, each by its root version
    std::optional<boost::unordered_flat_set<SSARef, std::hash<SSARef>>> m_capturedVariables;
    // Materialized LOADB-diamond booleans cannot fold into table literals.
    boost::unordered_flat_set<const LiftedInstruction *> m_diamondBoolLoads;

    // Natural loop bodies, one per header, merged over its latches; and the registers each body writes.
    // Members are stored sparsely: thousands of sequential loops would each cost a dense bitset
    // here (loops x blocks) while total membership is linear. Membership tests scan the block's
    // own loop list (m_loopsOfBlock), which is nesting-depth long; a shared mark array cannot
    // represent overlapping (nested) loops, whose floods would overwrite each other.
    struct LoopBody {
        std::vector<uint32_t> members;
        std::bitset<256> writes;
        // Owning header and (first) latch, for merge queries over loop arms.
        uint32_t header = static_cast<uint32_t>(-1);
        uint32_t latch = static_cast<uint32_t>(-1);
    };
    std::vector<LoopBody> m_loops;
    std::vector<std::vector<uint32_t>> m_loopsOfBlock;
    // the same with the arms that leave a loop, which are written inside it; filled by LoopsAround
    std::vector<std::vector<uint32_t>> m_loopsAround;
    boost::unordered_flat_map<int32_t, std::vector<uint32_t>> m_writtenLoops; // by block, the outer ones first
    // Whether any block is a loop latch: the top-level if-wrapper retry (endless-loop bodies)
    // only fires around loop structures, so loop-free functions skip it outright.
    bool m_hasLoopLatch = false;
    std::vector<int32_t> m_blockOfInstruction;

    // a `continue` runs the latch's statements; its copy is filled with clones of the latch's one lift
    struct LatchCopies {
        std::vector<std::shared_ptr<BlockStatementNode>> pending;
        std::optional<std::vector<std::shared_ptr<Statement>>> lifted;
    };
    std::unordered_map<int32_t, LatchCopies> m_latchCopies;
    std::unordered_set<const BlockStatementNode *> m_latchCopyNodes;

    // what one walk iteration emitted for the block it entered, chained in walk order; a shared tail clones its first lift
    struct BlockLift {
        uint32_t block;
        uint32_t next;
        std::vector<std::shared_ptr<Statement>> statements;
        // break/continue the walk emitted on reaching `next`
        std::vector<std::shared_ptr<Statement>> trailer{};
        std::shared_ptr<BlockLift> successor{};
        bool loopWrapper = false;
        // the exit and the innermost of the loops open around it, which its own `break` and `continue` mean
        uint32_t exit = ~0u, loop = ~0u;
        // where the walk ended
        uint32_t stop = ~0u;
    };
    std::unordered_map<uint32_t, std::shared_ptr<BlockLift>> m_blockLifts;
    // visited blocks a walk meets as a tail it must repeat, with the loop exit that tail runs to
    std::unordered_map<uint32_t, uint32_t> m_repeatedTails;
    // return block that is the join of the `if` currently lifting its arms; it renders once after
    // the statement instead of being duplicated inside an arm
    uint32_t m_joinReturnStop = ~0u;

    // union-find over the SSA versions phis join; a root identifies one variable
    std::unordered_map<SSARef, SSARef> m_variableParent;
    // merges whose value something other than another dead merge reads
    boost::unordered_flat_set<const LiftedInstruction *> m_livePhis;
    // per merge, its last input
    boost::unordered_flat_map<const LiftedInstruction *, int32_t> m_lastMerged;
    // per value, whether one of its own reads is a local's, and else the merges it goes on into
    struct LocalReads {
        bool local = false;
        std::vector<SSARef> into;
    };
    boost::unordered_flat_map<SSARef, LocalReads, std::hash<SSARef>> m_localReads;
    boost::unordered_flat_map<SSARef, bool, std::hash<SSARef>> m_frameValues;
    const AnalyzedFunction *m_frameValuesOf = nullptr;
    // per register, where a recorded local holds it
    std::array<std::vector<std::pair<int32_t, int32_t>>, 256> m_debugLocalRanges;
    // values a correlated read reaches outside their definition's dominance: each is a variable of its own
    boost::unordered_flat_set<SSARef, std::hash<SSARef>> m_splitBindings;
    boost::unordered_flat_set<SSARef, std::hash<SSARef>> m_pinnedBindings;
    // values of a local declared ahead of the loop that writes them: their stores assign it
    boost::unordered_flat_set<SSARef, std::hash<SSARef>> m_declaredAhead;
    bool m_registersShuffled = false;

    SSARef VariableOf(const SSARef &ref) {
        auto it = m_variableParent.find(ref);
        if (it == m_variableParent.end() || it->second == ref)
            return ref;
        // Iterative path compression: recursion overflows the native stack on version chains
        // tens of thousands long (one loop-carried register across thousands of sequential
        // loops links every version forward; debug-local resolution reads the oldest first).
        // Edges always join two ultimate roots, so the map stays a forest and the walk below
        // terminates; the bound turns a corrupted map into a graceful failure instead of a hang.
        SSARef root = it->second;
        auto jt = m_variableParent.find(root);
        if (jt == m_variableParent.end() || jt->second == root)
            return root;
        std::vector<SSARef> chain{ref};
        while (true) {
            if (chain.size() > m_variableParent.size())
                throw Fission::DecompilerError("malformed bytecode: register version parent cycle");
            chain.push_back(root);
            root = jt->second;
            jt = m_variableParent.find(root);
            if (jt == m_variableParent.end() || jt->second == root)
                break;
        }
        for (const SSARef &node : chain)
            m_variableParent[node] = root;
        return root;
    }
};

// Lifted closure bodies collected during the whole lift; the caller places them at the chunk top.
std::vector<std::shared_ptr<Statement>> TakeHoistedClosureImpls();
// Retry mode: share closure bodies instead of emitting one per site.
void SetForcedClosureLifting(bool enabled);
// Last retry: a nested function that cannot be lifted becomes one that raises the reason.
void SetLiftFailuresContained(bool enabled);
// how many did since the last call
size_t TakeContainedLiftFailures();

class ASTLifter : private ASTLifterFunctionState {
  public:
    std::shared_ptr<Expression> InvertCondition(const std::shared_ptr<Expression> &cond);
    explicit ASTLifter();

    ASTFunction Lift(AnalyzedFunction &analyzedFunction);
    ASTFunction LiftBody(AnalyzedFunction &analyzedFunction);
    void DeferChildLift(AnalyzedFunction &function, const std::shared_ptr<BlockStatementNode> &body);
    void DeferChildParam(int32_t index, const std::shared_ptr<Identifier> &name);
    void PrepareChild(AnalyzedFunction &target);
    std::shared_ptr<Expression> LiftCondition(const LiftedInstruction *inst);
    std::shared_ptr<Expression> LiftTest(const LiftedInstruction *inst);
    int32_t LinesBehind(int32_t last) const;
    void StampArm(const std::shared_ptr<BlockStatementNode> &arm, uint32_t armId, uint32_t nextId) const;
    void SetDebugNotes(FissionDebugNotes *debugNotes) { m_debugNotes = debugNotes; }
    void SetInlineSources(std::shared_ptr<const InlineSourceMap> sources);
    // off once the graph was rewritten: a store whose reader was folded away is no source `local`
    void SetKeepUnreadLocals(bool keep) { m_keepUnreadLocals = keep; }
    // some function of the program is called by no code left in it, so its body stands where its calls were
    void SetHoldsInlinedBodies(bool holds) { m_holdsInlinedBodies = holds; }
    void ReleaseRetainedState();
    bool HadShuffledRegisters() const { return m_hadShuffledRegisters; }
    // whether the chunk shows it was compiled above level 0
    bool Optimized() const { return m_optimized; }

    struct PinnedRegisterScope {
        ASTLifter *m_lpLifter;
        SSARef m_ref;
        bool m_inserted;

        PinnedRegisterScope(ASTLifter *lifter, SSARef ref) : m_lpLifter(lifter), m_ref(ref), m_inserted(lifter->m_pinnedRegisters.insert(ref).second) {}

        ~PinnedRegisterScope() {
            if (m_inserted)
                m_lpLifter->m_pinnedRegisters.erase(m_ref);
        }

        PinnedRegisterScope(const PinnedRegisterScope &) = delete;
        PinnedRegisterScope &operator=(const PinnedRegisterScope &) = delete;
    };

    // whether a register the closure takes by value is written again before `use` runs
    [[nodiscard]] bool CapturesStaleAt(const LiftedInstruction &closure, const LiftedInstruction *use) const;

    // Renders a closure at a constructor slot or its own block's return instead of declaring it; true when handled.
    // `capturesSelf` marks a named closure whose body reads its own binding, which needs the declaration.
    bool
    RenderClosureInPlace(const LiftedInstruction &closure, const std::shared_ptr<FunctionDeclarationNode> &function, bool anonymous, bool capturesSelf = false);

    // names anonymous functions after the chunk: the same bytecode always gives the same names
    void SeedAnonymousNames(const std::string &bytecode, const std::vector<std::string> &strings);

  private:
    uint32_t m_chunkHash = 0;
    boost::unordered_flat_map<uint32_t, uint32_t> m_anonymousUses;
    FissionDebugNotes *m_debugNotes = nullptr;
    bool m_hadShuffledRegisters = false, m_optimized = false;
    bool m_keepUnreadLocals = true;
    bool m_holdsInlinedBodies = false;
    std::shared_ptr<const InlineSourceMap> m_inlineSources;
    // GETIMPORT resolves at load time, so an import of a global the program reassigns reads a prologue local
    std::unordered_set<std::string> m_reassignedGlobals;
    // Records on each statement the inlined function its code came from, and notes each call rebuilt from an inlined body.
    void StampInlineSources(std::vector<std::shared_ptr<Statement>> &statements);
    std::string m_debugFunction;

    template <typename... Args> void Explain(std::format_string<Args...> format, Args &&...args) const {
        if (m_debugNotes)
            m_debugNotes->Add(FissionDebugStage::AST, format, std::forward<Args>(args)...);
    }

    template <typename... Args> void Explain(BasicBlock &block, std::format_string<Args...> format, Args &&...args) const {
        if (!m_debugNotes || !m_debugNotes->Enabled())
            return;
        m_debugNotes->AddBlock(FissionDebugStage::AST, m_debugFunction, block.dwBlockId, block.analysisNotes, std::format(format, std::forward<Args>(args)...));
    }

    void ExplainKeep(
        const LiftedInstruction *definition, std::string_view reason, const LiftedInstruction *consumer = nullptr, const LiftedInstruction *barrier = nullptr
    ) const;

    AnalyzedFunction *m_currentFunction = nullptr;

    // Reject malformed constant indices at the decompiler safety boundary.
    const LuauConstant &ConstantAt(long idx) const;
    // `class Name` at statement level stores the class into the global Name
    bool BindsClassGlobal(const LiftedInstruction &store) const;
    void BindClassName(ClassDeclarationNode &declaration, const SSARef &classRef);
    bool ClassIsLocal(const SSARef &classRef) const;

    ControlFlowTask LiftControlFlow(uint32_t currentBlockId, uint32_t stopBlockId, boost::unordered_flat_set<uint32_t> &visited);
    // the name of the closure `destination` holds: its own, or that of the debug local it is put in
    std::string ClosureName(const LiftedOperand &destination, const DeserializedFunction &proto, const AnalyzedFunction &child);
    std::string GetFunctionName(const DeserializedFunction *lpDeserialized) {
        if (lpDeserialized->debugName.has_value()) {
            // Debug names are attacker-controlled: a keyword or a name with spaces would produce
            // source that does not parse.
            const std::string &debugName = *lpDeserialized->debugName;
            if (Fission::IsValidLuauIdentifier(debugName))
                return debugName;
            return Fission::SanitizeLuauIdentifier(debugName, "fn");
        }

        const uint32_t id = lpDeserialized->bytecodeId;
        const uint32_t repeats = m_anonymousUses[id]++;
        return repeats == 0 ? std::format("anon_{}_{}", m_chunkHash, id) : std::format("anon_{}_{}_{}", m_chunkHash, id, repeats + 1);
    }

    std::vector<std::shared_ptr<Statement>> LiftBlockInstructions(const BasicBlock &block, bool forceDefinitions = false);
    std::vector<std::shared_ptr<Statement>> EmitBlockInstructions(const BasicBlock &block, bool forceDefinitions);
    // targets of `a, t.k = <multi-value>` whose temporaries each feed one adjacent move or store; empty when not that shape.
    // `call`: what gives the values, lifted
    std::vector<std::shared_ptr<Expression>> FoldMultiAssignment(
        const LiftedInstruction &def, const std::shared_ptr<Expression> &call, const std::vector<SSARef> &defs,
        std::vector<std::shared_ptr<Statement>> &statements, bool &declares
    );
    std::shared_ptr<BlockStatementNode> LatchCopy(uint32_t latchId);
    // clones of the first walk from `fromBlockId` up to `stopBlockId`; `second` when it ran into the innermost loop exit
    std::optional<std::pair<std::vector<std::shared_ptr<Statement>>, bool>> CloneLiftedWalk(uint32_t fromBlockId, uint32_t stopBlockId) const;
    void SpliceLatchCopies(std::vector<std::shared_ptr<Statement>> &statements);
    // The outermost loop the block heads that is not open yet.
    uint32_t LoopToOpen(uint32_t blockId) const;
    // Whether the block being walked ends in a branch of its own; the first block of an open loop's body does, a loop's test does not.
    bool Branches(uint32_t blockId) const;
    // Lifts a loop other than a counted one, all but the code it goes on to.
    ControlFlowTask LiftLoop(uint32_t index, boost::unordered_flat_set<uint32_t> &visited);
    // `part`: a term and whether it counts negated
    std::shared_ptr<Expression> LiftLoopTests(const Fission::LoopCondition &condition, std::pair<size_t, bool> part);
    // The same where tests run code of their own, `between`: what of it cannot stand in the condition goes to the end of `body`.
    std::shared_ptr<Expression> SettleLoopTests(
        const Fission::LoopCondition &condition, const boost::unordered_flat_map<uint32_t, std::vector<std::shared_ptr<Statement>>> &between,
        std::vector<std::shared_ptr<Statement>> &body
    );
    // Gives a value the `until` test merges from several arms of the body one name, which a `continue` must not jump over; the names, to be
    // declared ahead of the body, and in `registers` what each register held defined before.
    std::vector<std::string> ShareUntilValues(const Fission::LoopInfo &loop, std::vector<std::pair<uint8_t, bool>> &registers);
    // Declares the by-reference captured locals all passes of the loop share, those nothing closes inside it, and values the loop
    // leaves behind for a closure.
    void DeclareSharedCells(uint32_t loop, std::vector<std::shared_ptr<Statement>> &nodes);
    void MoveOutOfLoop(uint32_t index, std::vector<std::shared_ptr<Statement>> &nodes, size_t start);
    // Routed paths can move code that reads what a pass made to past the loop; the compiler never emits such a read.
    [[nodiscard]] std::vector<const LiftedInstruction *> ReadersPast(const SSARef &value, const Fission::LoopInfo &loop);
    // Declares them ahead of the loop, which then has to assign them.
    void DeclareOutliving(uint32_t loop, std::vector<std::shared_ptr<Statement>> &nodes);
    boost::unordered_flat_map<uint32_t, std::set<std::string>> m_outliving; // per loop
    // Keeps the last value of the loop variable in `reg` for such reads. True when there are any.
    bool KeepLoopVariable(
        const Fission::LoopInfo &loop, uint8_t reg, std::shared_ptr<Expression> &variable, std::vector<std::shared_ptr<Statement>> &body,
        std::vector<std::shared_ptr<Statement>> &nodes
    );
    // Where the block is a `break` or `continue` of a loop around the innermost: flags it and leaves the innermost.
    bool LeaveSeveralLoops(uint32_t to, std::vector<std::shared_ptr<Statement>> &nodes);
    bool IsNameTaken(const std::string &name) const;
    bool CanReach(uint32_t start, uint32_t target, uint32_t stopBlock, const boost::unordered_flat_set<uint32_t> &visitedScopes);
    std::shared_ptr<Expression> LiftExpression(const LiftedOperand &operand, bool forceExpression = false);
    std::shared_ptr<Expression> ConstantLiteral(int32_t index) const;
    std::shared_ptr<Expression>
    LiftCall(const LiftedInstruction &inst, int32_t instructionIndex, bool isNested, std::shared_ptr<Expression> calleeOverride = nullptr);
    // The population stores a constructor folds, in order, and which of their values render as a closure slot.
    struct TableLiteralPlan {
        struct Store {
            int32_t index;
            std::vector<bool> closureSlots;
        };
        std::vector<Store> stores;
        bool foundSetList = false;
        bool tableIsLocal = false;
    };
    // Lifts nothing. `assumeInlined` answers for an inlined table while that is still being decided. Nullopt for a malformed template.
    std::optional<TableLiteralPlan> PlanTableLiteral(const LiftedInstruction &inst, bool assumeInlined);
    std::shared_ptr<TableLiteralNode> RenderTableLiteral(const LiftedInstruction &inst, const TableLiteralPlan &plan);
    std::shared_ptr<TableLiteralNode> LiftTableLiteral(const LiftedInstruction &inst);
    // The location a SETGLOBAL, SETUPVAL or SETTABLE* writes.
    std::shared_ptr<Expression> LiftStoreTarget(const LiftedInstruction &store);
    // Resolve SETLIST elements for folded and deferred constructor paths.
    std::shared_ptr<Expression> LiftSetListElement(const LiftedInstruction &setList, size_t k, bool forceComputed);
    // Identify calls that require truncation when inlined into a spread-tail position.
    // the inline source the call an instruction belongs to was rebuilt from, or -1
    int32_t RebuiltFrom(int32_t instructionIndex) const;
    bool RecoveredCallReturnsOne(int32_t callDefIndex) const;
    bool IsMultretCall(const LiftedInstruction &callDef, int32_t callDefIndex) const;
    void KeepSingle(const LiftedOperand &value, const std::shared_ptr<Expression> &rendered) const;
    bool ShouldInline(const LiftedInstruction *inst);
    // Resolve a set of decisions together; used by helpers that inspect a whole range.
    void ResolveInlineBatch(const std::vector<const LiftedInstruction *> &instructions);
    void ResolveInlineWorklist(std::span<const LiftedInstruction *const> pending);
    void TakeForKept(const LiftedInstruction *inst);
    bool TentativeDecisionsHold(size_t from);
    bool SettlesInlined(const LiftedInstruction *inst, size_t from);
    // Mark the def chain of a value lifted inline so block lifting does not emit it again.
    void ConsumeInlinedDefs(const LiftedOperand &operand);
    void ConsumeInlinedInputs(const LiftedInstruction &def);
    bool ShouldInlineImpl(const LiftedInstruction *inst);
    bool SingleUse(const LiftedInstruction *inst) const;
    const LiftedInstruction *OnlyUser(const SSARef &ref) const;
    bool MustMaterialize(const LiftedInstruction *inst);
    std::optional<bool> InlinesConstructor(const LiftedInstruction *inst);
    bool InlinesCall(const LiftedInstruction *inst);
    bool RebuiltResultFeedsLowerCall(const LiftedInstruction *copy, bool adjacent) const;
    bool InlinesCopy(const LiftedInstruction *inst);
    bool InlinesValue(const LiftedInstruction *inst);
    static bool CanOperationRaise(LiftedOperation op);
    bool KeyMayRaise(const LiftedInstruction &store) const;
    // Luau never reallocates a parameter's register, so any write to it assigns the parameter.
    bool IsParameterRegister(int32_t reg) const { return reg < m_currentFunction->lpLiftedFunction->lpDeserialized->numparams; }
    // Prevent effectful definitions from crossing retained instructions.
    bool StaysAsStatement(const LiftedInstruction *e);
    // Defers `def`, read by `reader`, into the loop condition that renders it, and queues its inputs (a constructor's
    // population stores included) for the same decision.
    void DeferIntoCondition(
        const LiftedInstruction &def, const SSARef &value, const LiftedInstruction *reader,
        std::vector<std::pair<LiftedOperand, const LiftedInstruction *>> &pending
    );
    // True if the block of `def` dominates every block whose phi reads `value`.
    bool DominatesMerges(const LiftedInstruction &def, const LiftedOperand &value);
    // True if nothing of `inst` renders at its own position: it inlines, peeks at fastcall arguments, or fills an inlined constructor.
    bool RendersInline(const LiftedInstruction *inst);
    bool StoreTargetsFreshTable(const LiftedInstruction *e);
    bool UnrolledStore(const LiftedInstruction *store, const LiftedInstruction *table);
    bool IsConstructorElement(const LiftedInstruction *e);
    bool InliningReordersEffect(const LiftedInstruction *def, const LiftedInstruction *use);
    // True when a binding `def` reads is reassigned before `use`, so inlining would read the new value.
    bool InputRebound(const LiftedInstruction *def, const LiftedInstruction *use, int32_t skipIndex = -1, bool sameRegister = true);
    // True when a table-element snapshot read is stored over at the same key before this use.
    bool ElementReadStored(const LiftedInstruction *def, const LiftedInstruction *use, int32_t skipIndex);
    // True if an instruction satisfying `changes` runs on some path from `def` to `use` without re-running `def`.
    bool ChangedOnPath(const LiftedInstruction *def, const LiftedInstruction *use, const std::function<bool(const LiftedInstruction &)> &changes);
    // Adds to `seen` the blocks reachable from `pending` along successor (or predecessor) edges without entering block `avoid`; false past the budget.
    bool ReachAvoiding(std::vector<uint32_t> pending, bool forward, int32_t avoid, boost::unordered_flat_set<uint32_t> &seen) const;
    void ComputeLoopBodies();
    // True if a location `def` reads outside its registers may be written before one of its uses.
    bool ReadLocationChanged(const LiftedInstruction *def);
    // True if `inst` inlines into an operand of `use` that is evaluated after the operand holding `value`, so rendering keeps their order.
    bool RendersAfter(const LiftedInstruction &inst, const SSARef &value, const LiftedInstruction *use, int depthLimit = 16);
    // a rebuilt call's frame copy places `value` in its argument slot, or (`landing`) its landing copy holds its result: that slot and its reader
    std::pair<SSARef, const LiftedInstruction *> RebuiltCallSlot(const SSARef &value, const LiftedInstruction *user, bool landing = false) const;
    // What a value reads once inlined: its own register inputs first, a constructor's members among them, then those of the inputs inlined
    // into it.
    const ValueReads &CollectReads(const LiftedInstruction *def);
    void NameGlobalFunction(const LiftedInstruction &closure, FunctionDeclarationNode &function);
    // True if work `inst` does still follows the reads of `def` once those render where `reader` takes `value`. Luau evaluates operands
    // left to right, but reads a bare local only where the operation runs, and looks a method up after its arguments.
    bool EvaluatesAfter(const LiftedInstruction &inst, const LiftedInstruction *def, const SSARef &value, const LiftedInstruction *reader);
    // True if `inst` inlines into one of the three values the `for` loop `prep` opens starts from.
    bool FillsLoopHeader(const LiftedInstruction &inst, const LiftedInstruction &prep);
    // True if `inst` may run code of the program's own, a metamethod included.
    bool RunsCode(const LiftedInstruction &inst);
    // True if `node`, with every operand and constructor member that inlines into it, may run code or raise; `allocates` counts a new table
    // too. A table store stands for the member it renders as.
    bool TreeRunsCode(const LiftedInstruction *node, bool allocates = false, int depth = 0);
    // True if `value` is held in a cell a closure shares and something may still write.
    bool SharesCell(const SSARef &value);
    // What holds across the whole chunk; null when only this function is known.
    const Fission::ChunkFacts *Chunk() const;
    // True if nothing but the header of the generic loop `prep` opens runs from `def` to `prep`.
    bool RunsStraightInto(const LiftedInstruction *def, const LiftedInstruction *prep) const;
    // The FASTCALL ahead of the CALL at `callIndex`.
    static const LiftedInstruction *FastcallGuard(const std::vector<LiftedInstruction> &instrs, int32_t callIndex);
    // A LOADB-diamond boolean load: its value is the comparison collapsed later, not the literal.
    bool IsDiamondBoolLoad(const LiftedOperand &operand) const;
    // Registers a SETLIST stores and a call passes, at the versions read.
    std::vector<LiftedOperand> SetListElements(const LiftedInstruction &setList) const;
    std::vector<LiftedOperand> CallArguments(const LiftedInstruction &call) const;
    // Every register the value of `def` is worked out from, those its encoding only implies too.
    std::vector<LiftedOperand> ValueInputs(const LiftedInstruction &def) const;
    // The user of `ref` when every recorded use is the same instruction.
    const LiftedInstruction *SoleUser(const SSARef &ref) const;
    // whether a write of `current` at `here` assigns an existing variable: a predeclared register, a value a read merge joins,
    // or an older named value of the register defined in a block dominating `here`
    bool ReadPastItsLoop(const SSARef &value, int32_t here);
    bool WritesOuterCell(const SSARef &value, int32_t here) const;
    void JoinCell(const SSARef &value, const SSARef &other);
    // whether the variable `opening` opens is also written where the scope of `here` is over
    bool CellOutlivesScope(const SSARef &opening, int32_t here);
    // whether control gets to the block from where a closure takes the register by reference
    bool PastCapture(uint8_t reg, int32_t block);
    void RenameCell(const SSARef &opening, const std::string &from, const std::string &to);
    bool CarriesLocal(const SSARef &value, const LiftedInstruction *definition);
    bool OlderLocalEncloses(const SSARef &current, int32_t here);
    void EnsureDominatorIntervals();
    bool BlockDominates(int32_t dominator, int32_t block);
    const std::vector<uint32_t> &LoopsAround(int32_t block);
    // Tells each statement writing a variable that closures share how many loops around it that variable outlives.
    const std::vector<uint32_t> &WrittenLoopsAround(int32_t block);
    bool EndsWithPass(int32_t reg, uint32_t loop);
    bool EndsWithArm(const SSARef &value, int32_t block, uint32_t loop);
    void MarkSharedWrites(const std::vector<std::shared_ptr<Statement>> &statements);
    int32_t DefinitionBlock(const LiftedInstruction *definition);
    const LiftedInstruction *ReachingDefinition(const SSARef &current, int32_t here);
    std::optional<int32_t> ReachingVersion(const SSARef &current, int32_t here);
    // the version a register holds where a loop is entered: the header's merge, or what reaches it
    bool ComesRound(const SSARef &value, const Fission::LoopInfo &loop);
    std::optional<int32_t> VersionAhead(const Fission::LoopInfo &loop, uint8_t reg);
    // the variables the tests of a loop read that hold a value from ahead of the pass
    std::set<std::string> CarriedIntoTests(const Fission::LoopInfo &loop);
    // whether `value` was made before the loop, or its header merges one that was
    bool MadeAhead(const Fission::LoopInfo &loop, const SSARef &value);
    bool NamedInBranch(uint8_t reg, uint32_t header, int32_t before);
    bool ArmLocalOutlives(uint32_t header, uint32_t join, int32_t reg);
    bool ReadOnlyInArms(uint32_t header, uint32_t join, int32_t reg);
    bool OnlyBoundsNumericFor(const LiftedOperand &target);
    // whether `def` is the nil a bare `local x` loads, read by nothing but merges nothing reads
    bool UnreadNilDeclaration(const LiftedInstruction *def) const;
    // the constant nothing reads that `reaching` is, or that the merges nothing reads carry down to it: a local holds its register still
    const LiftedInstruction *UnreadInitializer(const LiftedInstruction *reaching);
    bool OutlivesItsLoops(const LiftedInstruction *declaration, int32_t here);
    void IndexRegisterWitnesses();
    // whether `object.key` names a builtin of a library alias that no FASTCALL in scope invokes, so the source indexed it with brackets
    bool UnresolvedBuiltinMember(const LiftedInstruction *object, const std::string &key) const;
    bool RegisterHeldAfterUse(int32_t reg, const LiftedInstruction *user, const std::function<bool(const LiftedInstruction *)> &inlined) const;
    // whether `reader` is a branch ahead of `step`
    bool DecidesBefore(const LiftedInstruction *reader, const LiftedInstruction &step) const;
    // whether every register above `reg` written after `user` feeds the next write of `reg`: an expression bound for it, not a local holding it
    bool OperandsOfNextWrite(int32_t reg, const LiftedInstruction *user) const;
    // The one instruction reading `ref`, not counting a table's own population stores or a fastcall peeking at its arguments.
    const LiftedInstruction *ValueReader(const SSARef &ref) const;
    // What reads the value of `inst`, what reads the result of that, and so on, each with the value it reads.
    std::vector<std::pair<const LiftedInstruction *, SSARef>> ReadersUp(const LiftedInstruction &inst) const;
    struct Meeting {
        const LiftedInstruction *at;
        bool firstAhead;
    };
    // The first instruction the values of both go into, and whether it evaluates `first` ahead of `second`.
    std::optional<Meeting> MeetingOf(const LiftedInstruction &first, const LiftedInstruction &second) const;
    // Follows the inlined value `inst` defines through its single readers, entering an inlined constructor through its population
    // store, until it reaches `target` (a reader, or a constructor it is stored into); returns the value read there.
    std::optional<SSARef> InlinedChainInto(const LiftedInstruction &inst, const LiftedInstruction *target, int depthLimit = 16);
    // True if a debug local in `reg` begins right after `inst` (and its AUX word), so `inst` declares it.
    bool BeginsDebugLocal(const LiftedInstruction &inst, int32_t reg) const;
    const std::vector<RecordedLocal> &LocalsOf(int32_t reg) const;
    bool WritesDebugLocal(const LiftedInstruction *inst) const;
    // whether `inst` writes the first value of a variable closures share
    bool OpensCell(const LiftedInstruction &inst);
    // A later write to a captured variable whose declaration was never emitted; assigns instead.
    bool AssignsCapturedOrphan(const LiftedInstruction &inst);
    // True if `inst` writes the first of the values merged into a local recorded from the merge on.
    bool OpensRecordedMerge(const LiftedInstruction &inst, const SSARef &value);
    // True if `inst`'s write to `target` declares a local although its register was used before.
    bool DeclaresLocal(const LiftedInstruction &inst, const LiftedOperand &target);
    // True if `target` is a by-reference captured value created inside a loop and never carried to the
    // loop header: each iteration owns a fresh cell, so its declaration belongs at the definition
    // instead of being hoisted above the loop (where every iteration would share one binding).
    const std::tuple<int32_t, int32_t, int32_t> &LoopSpanOf(uint32_t loopIndex) const;
    // whether the register holds a variable of a generic `for` around the block, and a value of it is read past a loop inside that one
    bool HoldsLoopVariablePastInnerLoop(int32_t reg, int32_t here);
    int32_t PrunedJumpBack(int32_t last, int32_t exitHead) const;
    int32_t PassEndOf(uint32_t loopIndex) const;
    bool FillsFrameOf(const LiftedInstruction &reader, int32_t reg) const;
    bool MayBeInlined(const LiftedInstruction *instruction);
    bool HeldPast(int32_t reg, const LiftedInstruction *user);
    bool FreedByStore(const LiftedInstruction &store, int32_t reg);
    [[nodiscard]] bool StoresOwnField(const SSARef &value, const LiftedInstruction &reader) const;
    bool StoresNested(const LiftedInstruction &store, int32_t reg);
    bool FreedByRebuiltCall(const LiftedInstruction &reader, int32_t reg);
    bool ReplacedByRebuiltCall(const LiftedInstruction &reader, int32_t reg) const;
    bool OutlivesRead(const SSARef &value);
    // The first register above the targets of the list that `call`, copied down from `temp` into `target`, is a value of; -1 when a local
    // lived between the two.
    int32_t ListFrame(const LiftedInstruction &call, int32_t target, int32_t temp) const;
    bool KeptInLocal(const SSARef &value);
    bool ReadLater(int32_t written, const LiftedInstruction &reader) const;
    bool ReadOnLaterLine(const SSARef &value, const LiftedInstruction &reader);
    bool IsTemporary(const SSARef &value);
    const LiftedInstruction *CountsFrom(const LiftedInstruction &merge);
    std::optional<SSARef> WrittenOver(const SSARef &value) const;
    const LiftedInstruction *LookupOver(const SSARef &value) const;
    bool SharesLine(const LiftedInstruction &first, const LiftedInstruction &second) const;
    bool FillsLoopSlot(SSARef value);
    bool TestsClosureCall(const LiftedInstruction &call, const LiftedInstruction &test) const;
    bool ComputedAbove(const LiftedInstruction &reader, int32_t reg);
    bool ClosedBetween(uint8_t reg, const LiftedInstruction *from, const LiftedInstruction *to);
    int32_t EvaluatedBy(const LiftedInstruction &reader) const;
    void KeepNamesApart(AnalyzedFunction &function);
    bool UnreadValue(const SSARef &value) const;
    bool OpensOuterCell(const SSARef &value, int32_t here);
    bool OperandFromTop(const SSARef &value) const;
    bool MadeForOneStore(const LiftedInstruction &made, const SSARef &value) const;
    bool TakenFromTop(const LiftedInstruction *value, const SSARef &written);
    bool StandsAbove(const SSARef &value, const LiftedInstruction &declaration, int depth = 0);
    bool StartsCellAnew(const LiftedInstruction &inst, const SSARef &value);
    bool DeclaresLoopLocal(const LiftedInstruction &inst, const LiftedOperand &target);
    // a CLOSEUPVALS that only precedes a return out of a loop ends no cell for the paths that continue
    bool ClosesBeforeReturn(int32_t closeIndex, int32_t captureIndex) const;
    bool ClosesInPass(int32_t closeIndex, uint32_t loop) const;
    bool ClosedEachPass(int32_t reg, uint32_t loop) const;
    std::optional<uint32_t> InnermostLoopOf(int32_t block) const;
    // the current function's upvalue closes from the first at or past `from`; all of them when they are not in position order
    std::vector<std::pair<int32_t, uint8_t>>::const_iterator ClosesFrom(int32_t from) const;
    const PhiIndex &Phis();
    // a live merge outside what `here` dominates joins a value of `reg` made there with another, a parameter's own included
    bool MergeSpansWrite(uint8_t reg, int32_t here);
    void CollectListStores();
    void CollectCompoundAssignments();
    // Drops compounds whose right-hand side does not fully inline: a part left as a statement would run before the load.
    void KeepOrderedCompoundAssignments();
    // names every version of R(base)..R(base+2) defined inside the loop, so body writes and reads share one local
    void NameLoopControlVersions(const boost::unordered_flat_set<uint32_t> &loopBlocks, int base, const std::array<std::string, 3> &names);
    int32_t BlockOf(const LiftedInstruction *inst) const {
        const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
        if (instructions.empty() || inst < instructions.data() || inst >= instructions.data() + instructions.size())
            return -1;
        return m_blockOfInstruction[inst - instructions.data()];
    }
    std::string ResolveVariableName(const LiftedOperand &op, bool markDefined = true);
    // The register's previous write in this block belongs to a differently named variable.
    bool RegisterHeldOtherVariable(const LiftedInstruction &inst, const LiftedOperand &target);
    void SeedEnclosingNames(AnalyzedFunction &target);
    // the last seed: the current function's enclosing names and the link to them, the names it added in order, and the set built from them
    struct EnclosingSeed {
        AnalyzedFunction::SharedNames from;
        std::shared_ptr<const AnalyzedFunction::SharedNames> outer;
        std::vector<std::string> added;
        std::shared_ptr<const boost::unordered_flat_set<std::string>> names;
    } m_enclosingSeed;
    std::vector<std::string> m_enclosingScratch;
    // DetectOrChain's visited links: a block is visited in the current walk when its stamp is the walk's epoch
    std::vector<uint32_t> m_chainStamp;
    uint32_t m_chainEpoch = 0;
    bool m_chainWalkActive = false;
    // Lambda-lift a shared closure prototype: its body is emitted once as a local function whose
    // leading parameters are the captured variables, and each site forwards its own captures.
    bool TryLambdaLiftClosure(
        const LiftedInstruction &inst, int32_t siteIndex, AnalyzedFunction &target, const DeserializedFunction &proto,
        const std::vector<std::pair<std::string, int32_t>> &captures, bool capturesSelf, const std::string &funcName,
        std::vector<std::shared_ptr<Statement>> &statements
    );
    // Where the arms of `testId`'s test meet inside the region ending at `stopBlockId`; InvalidBlockId when each runs to that end alone.
    // The walk asks once per branch and takes the answer as it is. `compoundTest`: DetectOrChain built the test.
    uint32_t JoinOfArms(uint32_t testId, uint32_t trueIdx, uint32_t falseIdx, uint32_t stopBlockId, bool compoundTest);
    // Where two arms meet by the graph alone in this pass of the open loop; -1 when nowhere. `loopJumpsExit`: a `continue` or a jump into
    // a shared `return` may skip the join.
    int32_t FindMergeBlock(uint32_t branchA, uint32_t branchB, bool loopJumpsExit = false);
    // Nearest common post-dominator of two arms: where both paths necessarily meet on the way to the
    // function exit. Computed over the reversed CFG with a virtual exit, so it does not depend on
    // block layout (the hard tier shuffles blocks). -1 when the arms never rejoin.
    int32_t NearestCommonPostDominator(uint32_t branchA, uint32_t branchB);
    const std::vector<SSARef> &UserRefsOfRegister(uint8_t reg);
    const OlderValues &OlderValuesOf(uint8_t reg);
    struct RegisterWrite {
        // held: a fresh local in the register a dead local freed
        bool defined, fresh, fills, held;
    };
    RegisterWrite ClassifyRegisterWrite(const LiftedInstruction &inst);
    bool OnMainLine(int32_t there, int32_t here);
    bool FreedForNewLocal(const SSARef &value, int32_t here);
    std::optional<boost::unordered_flat_set<int32_t>> JoinedFrom(const SSARef &value, int32_t here, int32_t from);
    bool JoinsValueFromElsewhere(const SSARef &value, int32_t here, int32_t from);
    bool MergeStartsLocal(const SSARef &value, int32_t here, int32_t from);
    bool MergeStandsAbove(const SSARef &merged, uint32_t header);
    bool MergeOpensRecordedLocal(const SSARef &merged, uint32_t header, bool pastTest = false);
    void BuildPostDominators();
    // True if a pass of the innermost open loop ends in `blockId`, so going there is a `continue`.
    bool IsInnermostLoopLatch(uint32_t blockId) const;
    // True if going to `blockId` is a `break` or `continue` of a loop being lifted, even where the block only jumps on.
    bool EndsOpenPass(uint32_t blockId) const;

    // Pure shared value arms may be re-lifted without duplicating effects.
    bool IsDuplicableValueArm(uint32_t blockId, uint32_t stopBlockId) const;
    // Extend safe re-lifting across pure short-circuit regions that reconverge at one merge.
    bool IsDuplicablePureRegion(uint32_t startId, uint32_t stopBlockId) const;
    // Blocks of a forward region entered only at `start` and ending at `stop` or a return.
    std::optional<std::vector<uint32_t>>
    SharedTailRegion(uint32_t start, uint32_t stop, size_t maxInstructions = 64, size_t maxBlocks = 6, bool singleEntry = true) const;

    // Hoist phi targets that must outlive branch scopes.
    // whether a call statement declares `name` among its results
    static bool ResultNamed(const std::shared_ptr<Statement> &statement, const std::string &name);
    // makes such a call assign its results, the others declared ahead of it; how many declarations that took
    static size_t AssignResults(std::vector<std::shared_ptr<Statement>> &statements, size_t at, const std::string &name);
    static bool AssignInstead(std::vector<std::shared_ptr<Statement>> &statements, const std::string &name, bool inLoops = false);
    enum class NameAhead { Free, Dead, Read };
    NameAhead HeldNameAhead(const SSARef &value, int32_t block);
    bool HoistOutlivingLocals(uint32_t header, uint32_t join, const IfStatementNode &branch, std::vector<std::shared_ptr<Statement>> &nodes);
    void HoistPhiLocals(
        int32_t mergeIdx, uint32_t stopBlockId, uint32_t headerBlockId, int32_t headerIndex, const std::shared_ptr<IfStatementNode> &ifStmt,
        std::vector<std::shared_ptr<Statement>> &nodes, const boost::unordered_flat_set<int32_t> &definedBeforeBranches,
        int32_t from = std::numeric_limits<int32_t>::max(), // the header's instruction the merged value starts to be worked out at
        bool passBody = false                               // `nodes` is the body of the innermost loop, and what ends the pass is added to it
    );

    // Materialized comparison encoded as a LOADB diamond.
    struct BoolMaterialization {
        std::shared_ptr<Statement> assignment; // `Rd = <comparison>`
        uint32_t continueBlock;                // merge block (T) to keep lifting from
    };
    // Collapse a matching LOADB diamond into a boolean expression.
    // Without `build` only the diamond's shape is checked and nothing is lifted.
    std::optional<BoolMaterialization> DetectBooleanMaterialization(uint32_t headerId, bool build = true);

    // The tests and values between a header and the join of one variable, written by one `and`/`or` expression.
    struct ValueChain {
        struct Term {
            const LiftedOperand *value = nullptr;    // a leaf holding a value
            const LiftedInstruction *test = nullptr; // a leaf comparing
            bool written = false;                    // the value is computed here, not read from another variable
            bool isAnd = false, inverted = false;
            std::vector<size_t> last; // of an inner term, the last one first
        };
        uint32_t header = 0, join = 0;
        std::vector<Term> terms;
        size_t root = 0;
        std::vector<uint32_t> blocks;                        // past the header
        std::vector<const LiftedInstruction *> headerValues; // the header's own writes of the variable
        const LiftedInstruction *write = nullptr;            // any write of the variable
    };
    // Only for a chain with a block several of its tests come to: nested `if`s would copy it.
    std::optional<ValueChain> DetectValueChain(uint32_t headerId);
    std::shared_ptr<Expression> LiftValueChain(const ValueChain &chain);
    // The statement giving the variable the chain's value, bound as one of its writes is.
    std::vector<std::shared_ptr<Statement>> BindValueChain(const ValueChain &chain);

    // Short-circuit OR chain whose headers share one body.
    struct OrChainInfo {
        std::shared_ptr<Expression> condition; // a or b or c ...
        uint32_t bodyIdx;                      // shared then-body block (the OR target)
        uint32_t elseIdx;                      // block reached when every term is false
        std::vector<uint32_t> chainBlocks;     // the header blocks subsumed into `condition`
        std::vector<uint32_t> passedBlocks{};  // constant tests the else edge runs through to reach `elseIdx`
    };
    // Match consecutive headers ending in the inverted term that distinguishes OR from AND.
    // Lifting the condition marks its definitions processed; without `build` only the structure is returned.
    std::optional<OrChainInfo> DetectOrChain(uint32_t headerId, bool build = true);
    std::optional<OrChainInfo> DetectGuardRegion(uint32_t headerId, bool build = true);
    // Whether folding `region` into the test it is entered by at `entryId` loses nothing: past the entry it holds only values, and
    // each is read, merges included, inside the region alone or cannot raise and is printed wherever it is read.
    bool ConfinedToRegion(const std::set<uint32_t> &region, uint32_t entryId);
    // Whether `value`, and every merge or copy it goes on into, is only ever tested for truth.
    bool UsedOnlyAsTruthiness(const SSARef &value) const;
    // an empty arm ahead of an `elseif` left through a jump the graph threaded into this test
    bool LeavesEmptyArm(const BasicBlock &test) const;
    // Whether the test falls into an arm holding nothing but the jump to `join`.
    bool JumpsPastEmptyArm(const BasicBlock &test, uint32_t join) const;

    std::optional<std::string> LoopDebugName(int32_t reg, int32_t prepIndex) const;
};
