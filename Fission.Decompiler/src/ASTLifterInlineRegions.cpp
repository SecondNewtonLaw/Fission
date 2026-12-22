//
// Created by Dottik on 1/10/2026.
//

#include "ASTLifter.hpp"
#include "FissionAllocator.hpp"

#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/InlineRegionMarker.hpp"

#include <cstring>

void ASTLifter::StampInlineSources(std::vector<std::shared_ptr<Statement>> &statements) {
    const auto &lifted = *m_currentFunction->lpLiftedFunction;
    const auto at = [](const std::vector<int32_t> &table, int32_t pc, int32_t fallback) {
        return pc >= 0 && static_cast<size_t>(pc) < table.size() ? table[pc] : fallback;
    };
    for (const auto &statement : statements) {
        if (!statement)
            continue;
        if (statement->originPc >= 0) {
            statement->inlineSource = at(lifted.inlineOrigin, statement->originPc, -1);
            const auto *function = lifted.lpDeserialized;
            if (const auto pc = static_cast<size_t>(statement->originPc); function && !function->lineinfo.empty() && pc < function->abslineinfoOffset) {
                const size_t offset = function->abslineinfoOffset + (pc >> function->linegaplog2) * sizeof(int);
                if (offset + sizeof(int) <= function->lineinfo.size() && pc < function->lineinfo.size()) {
                    int base = 0;
                    std::memcpy(&base, function->lineinfo.data() + offset, sizeof(int));
                    statement->sourceLine = base + function->lineinfo[pc];
                }
            }
        }
        ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &body) { StampInlineSources(body); });
        if (const int32_t call = at(lifted.recoveredCallAt, statement->originPc, -1); call >= 0)
            InlineRegionMarker::MarkRecovered(statement, lifted.recoveredCalls[call]);
    }
}
