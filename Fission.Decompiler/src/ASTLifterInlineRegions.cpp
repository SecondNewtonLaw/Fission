//
// Created by Dottik on 1/10/2026.
//

#include "ASTLifter.hpp"
#include "FissionAllocator.hpp"

#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/ScopedRewriter.hpp"

// Whether a statement can be of the body: what the caller does with a call's value next carries the callee's line, its tests and the
// constants they choose among them.
static bool MayStandIn(const LiftedFunction &body, const std::shared_ptr<Statement> &statement, LiftedOperation operation) {
    const auto loads = [](LiftedOperation each) { return each == LiftedOperation::LOAD || each == LiftedOperation::LOADNJUMP; };
    const auto tests = [](LiftedOperation each) {
        switch (each) {
        case LiftedOperation::JUMPIF:
        case LiftedOperation::JUMPIFNOT:
        case LiftedOperation::JUMPIFEQ:
        case LiftedOperation::JUMPIFLE:
        case LiftedOperation::JUMPIFLT:
        case LiftedOperation::JUMPIFNOTEQ:
        case LiftedOperation::JUMPIFNOTLE:
        case LiftedOperation::JUMPIFNOTLT:
        case LiftedOperation::JUMPXEQK:
        case LiftedOperation::AND:
        case LiftedOperation::OR:
        case LiftedOperation::ANDK:
        case LiftedOperation::ORK:
        case LiftedOperation::CONDVALUE:
            return true;
        default:
            return false;
        }
    };
    if (NodeAs<IfStatementNode>(statement))
        return std::ranges::any_of(body.instructions, tests, &LiftedInstruction::operation);
    return !loads(operation) || std::ranges::any_of(body.instructions, loads, &LiftedInstruction::operation);
}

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
            if (m_inlineSources && statement->inlineSource >= 0)
                if (const auto body = m_inlineSources->lifted.find(m_inlineSources->sources[statement->inlineSource].function);
                    body != m_inlineSources->lifted.end() && !MayStandIn(*body->second, statement, lifted.instructions[statement->originPc].operation))
                    statement->inlineSource = -1;
            // a call rebuilt from an inlined body has no line of its own
            statement->sourceLine = at(lifted.recoveredCallAt, statement->originPc, -1) >= 0
                                        ? -1
                                        : lifted.lpDeserialized->LineAt(statement->originPc).value_or(statement->sourceLine);
            if (Fission::AsVariableStore(statement))
                statement->linesBehind = LinesBehind(statement->originPc);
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
    // a chain over several lines puts an outcome in place ahead of each of its later links, on the line before
    for (size_t at = 1; at < statements.size(); ++at) {
        const auto *branch = NodeAs<IfStatementNode>(statements[at]);
        const auto first = branch ? Fission::AsVariableStore(statements[at - 1]) : std::nullopt;
        if (!first)
            continue;
        for (const auto &arm : {branch->thenBranch, branch->elseBranch})
            if (const auto next = arm && !arm->body.empty() ? Fission::AsVariableStore(arm->body.front()) : std::nullopt;
                next && AsLiteral<BooleanLiteralNode>(next->value) && Fission::Conditions::SameOperand(next->target, first->target))
                arm->body.front()->linesBehind = 0;
    }
}
