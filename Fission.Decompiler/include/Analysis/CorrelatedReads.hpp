//
// Created by Dottik on 15/12/2026.
//
#pragma once

#include <vector>

struct AnalyzedFunction;
struct SSARef;

namespace Fission {
    // A read of a merge whose other inputs only arrive on paths a repeated test of the same value rules out at the read
    // reads the one input left. Two locals sharing one register on exclusive paths then stay two variables. Returns the
    // values that gained such reads, which their definitions no longer dominate.
    std::vector<SSARef> SpecializeCorrelatedReads(AnalyzedFunction &function);
} // namespace Fission
