//
// Created by Dottik on 30/11/2025.
//

#pragma once
#include "BytecodeLifter.hpp"
#include "DenominatorAnalysis.hpp"
#include "FissionDebugNotes.hpp"

#include <bitset>
#include <map>
#include <optional>
#include <set>
#include <stack>

#include <boost/unordered/unordered_flat_map.hpp>

enum class AccessType { NoAccess, Read, Write, ReadWrite, Deferred /* calculated during second pass */ };

struct RegisterRange {
    int first = 0, count = 0;
    // runs up to the stack's top, wherever a multret producer left it; `count` is then 0
    bool open = false;

    [[nodiscard]] bool Contains(int reg) const { return reg >= first && reg < first + count; }
};

class SSABuilder {
    FissionDebugNotes *m_debugNotes = nullptr;
    // per reachable instruction that reads up to the stack's top: the first result register of the multret producer that set it
    boost::unordered_flat_map<const LiftedInstruction *, int> m_openTops;
    std::string m_debugFunction;

    template <typename... Args> void Explain(BasicBlock &block, std::format_string<Args...> format, Args &&...args) const {
        if (!m_debugNotes || !m_debugNotes->Enabled())
            return;
        m_debugNotes->AddBlock(FissionDebugStage::SSA, m_debugFunction, block.dwBlockId, block.analysisNotes,
                               std::format(format, std::forward<Args>(args)...));
    }

    template <typename... Args> void ExplainDetail(BasicBlock &block, std::format_string<Args...> format, Args &&...args) const {
        if (m_debugNotes && m_debugNotes->Enabled())
            m_debugNotes->AddBlock(FissionDebugStage::SSA, m_debugFunction, block.dwBlockId, block.analysisNotes,
                                   std::format(format, std::forward<Args>(args)...), false);
    }

    template <typename... Args> void Explain(std::format_string<Args...> format, Args &&...args) const {
        if (m_debugNotes)
            m_debugNotes->Add(FissionDebugStage::SSA, format, std::forward<Args>(args)...);
    }

    /*
     *  Stack of active SSA versions.
     */
    std::vector<std::vector<int>> versionStack;
    /*
     *  RegID to next available SSA version.
     */
    std::vector<int> versionCounter;
    /*
     *  Block x register: header phis that exist only for the FOR*PREP read, which runs on loop entry.
     */
    std::vector<std::bitset<256>> entryOnlyPhis;
    /*
     *  Block x register: a generic-for header's variables, which no entry edge brings a value for.
     */
    std::vector<std::bitset<256>> genericVariables;
    /*
     *  Where a block noting a selector's value goes on past the selector's tests, and the registers a path from there still reads.
     */
    struct NotedPath {
        uint32_t target;
        std::bitset<256> read;
    };
    boost::unordered_flat_map<uint32_t, NotedPath> notedPaths;

    void FindNotedPaths(const AnalyzedFunction &func);

    std::vector<int> &VersionsOf(int32_t reg);

    int32_t NewVersion(int32_t reg);

    int32_t CurrentVersion(int32_t reg);

    void FindOpenTops(const AnalyzedFunction &func);
    // GetImplicitReads with an open range closed at its producer's first result; empty in code the entry never reaches.
    [[nodiscard]] std::optional<RegisterRange> ImplicitReads(const LiftedInstruction &inst) const;

    void ComputeLiveness(
        const AnalyzedFunction &func, int maxRegs, std::vector<std::bitset<256>> &liveIn, std::vector<std::bitset<256>> &liveInNormal
    );

    void CreatePhiNodes(AnalyzedFunction *lpOriginalFunction, const std::map<int32_t, DominatorInfo> &domInfo);

    std::vector<int> RenameBlock(int blockId, AnalyzedFunction &func);
    void Rename(int blockId, AnalyzedFunction &func, const std::map<int32_t, DominatorInfo> &domInfo);

  public:
    static AccessType GetRegisterAccess(const LiftedInstruction &op, size_t operandIndex);
    static std::vector<int> GetImplicitDefinitions(const LiftedInstruction &inst);
    // The registers read as one range, in order; nullopt when the operands name every read.
    static std::optional<RegisterRange> GetImplicitReads(const LiftedInstruction &inst);
    // Whether the instruction sets the stack's top past its results, which start at operand 0.
    static bool IsMultret(const LiftedInstruction &inst);
    static bool WritesFirstOperand(const LiftedInstruction &inst);

    // Every register the instruction surely gives a value, once each; of a multret list the first alone.
    template <typename Visit> static void ForEachWrite(const LiftedInstruction &inst, Visit visit) {
        const int named = WritesFirstOperand(inst) ? inst.operands[0].value.reg : -1;
        if (named >= 0)
            visit(named);
        for (const int reg : GetImplicitDefinitions(inst))
            if (reg != named)
                visit(reg);
    }

    void Build(AnalyzedFunction &func);
    void SetDebugNotes(FissionDebugNotes *debugNotes) { m_debugNotes = debugNotes; }
};
