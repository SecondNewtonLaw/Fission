//
// Created by Dottik on 30/11/2025.
//

#pragma once
#include "ControlFlowAnalyzer.hpp"
#include <algorithm>
#include <map>
#include <set>
#include <vector>

struct DominatorInfo {
    int32_t idom = -1; // immediate denominator (parent)
    std::vector<int32_t> children;
    std::set<int32_t> dominanceFrontier;
};

std::map<int32_t, DominatorInfo> AnalyzeDenominators(const AnalyzedFunction &func);

inline constexpr int32_t kUnreachedBlock = INT32_MIN;

// immediate dominator per block id: -1 for the entry, kUnreachedBlock for blocks the entry never reaches
std::vector<int32_t> ImmediateDominators(const AnalyzedFunction &func);
inline bool DominatorReached(const std::vector<int32_t> &idom, int64_t id) { return id >= 0 && static_cast<uint64_t>(id) < idom.size() && idom[id] != kUnreachedBlock; }
inline int32_t DominatorOf(const std::vector<int32_t> &idom, int64_t id) { return DominatorReached(idom, id) ? idom[id] : -1; }

// answers "does a dominate b" exactly as walking b's idom chain would, in O(1)
class DominatorIntervals {
  public:
    explicit DominatorIntervals(const std::vector<int32_t> &idom);
    bool Dominates(int64_t ancestor, int64_t block) const {
        if (ancestor == block)
            return true;
        if (!DominatorReached(m_idom, ancestor) || !DominatorReached(m_idom, block))
            return false;
        return m_enter[ancestor] <= m_enter[block] && m_leave[block] <= m_leave[ancestor];
    }

  private:
    const std::vector<int32_t> &m_idom;
    std::vector<uint32_t> m_enter, m_leave;
};
