//
// Created by Dottik on 1/10/2026.
//

#include "ASTLifter.hpp"
#include "FissionAllocator.hpp"

#include "AbstractSyntaxTree/Traversal.hpp"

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
            // a call rebuilt from an inlined body has no line of its own
            statement->sourceLine = at(lifted.recoveredCallAt, statement->originPc, -1) >= 0
                                        ? -1
                                        : lifted.lpDeserialized->LineAt(statement->originPc).value_or(statement->sourceLine);
            if (const auto list = m_listStores.find(statement->originPc); list != m_listStores.end())
                if (auto *store = NodeAs<AssignmentStatementNode>(statement)) {
                    store->listStore = list->second.first;
                    store->listIndex = list->second.index;
                    store->listCount = list->second.count;
                    store->bListValue = list->second.ownValue;
                    store->bListTable = list->second.ownTable;
                    store->bListKey = list->second.ownKey;
                    store->bListByLine = list->second.byLine;
                }
        }
        ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &body) { StampInlineSources(body); });
    }
}
