//
// Created by Dottik on 23/9/2026.
//

#include "ASTLifter.hpp"
#include "ASTLifterShared.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Analysis/LoopInfo.hpp"
#include "FissionAllocator.hpp"

#include <algorithm>
#include <functional>
#include <limits>
#include <map>
#include <queue>
#include <ranges>
#include <set>

#ifndef NDEBUG
#if defined(__clang__)
#pragma clang optimize off
#endif
#endif

static bool IsComparison(const std::shared_ptr<Expression> &value) {
    const auto compare = NodeCast<BinaryExpressionNode>(value);
    return compare && (compare->op == "==" || compare->op == "~=" || compare->op == "<" || compare->op == "<=" || compare->op == ">" || compare->op == ">=");
}

static bool YieldsBoolean(const std::shared_ptr<Expression> &value) {
    const auto negation = NodeCast<UnaryExpressionNode>(value);
    return IsComparison(value) || (negation && negation->op == "not ");
}

// an empty `if` tests and goes on either way: a statement, or the last term of a condition with no body
static bool Decides(const BasicBlock &test) { return test.ifStatementTrue && test.ifStatementFalse && *test.ifStatementTrue != *test.ifStatementFalse; }

std::optional<ASTLifter::BoolMaterialization> ASTLifter::DetectBooleanMaterialization(uint32_t headerId, bool build) {
    const auto &blocks = m_currentFunction->basicBlocks;
    if (headerId >= blocks.size())
        return std::nullopt;
    const auto &H = blocks[headerId];
    if (!H.ifStatementTrue.has_value() || !H.ifStatementFalse.has_value() || !H.lpTail)
        return std::nullopt;

    const uint32_t tIdx = *H.ifStatementTrue;  // jump-taken target
    const uint32_t fIdx = *H.ifStatementFalse; // fall-through
    if (tIdx >= blocks.size() || fIdx >= blocks.size())
        return std::nullopt;

    auto firstReal = [&](const BasicBlock &blk) -> const LiftedInstruction * {
        if (!blk.lpHead || !blk.lpTail)
            return nullptr;
        for (int i = blk.lpHead->instructionIndex; i <= blk.lpTail->instructionIndex; ++i) {
            const auto &ins = m_currentFunction->lpLiftedFunction->instructions[i];
            if (ins.operation != LiftedOperation::NOP)
                return &ins;
        }
        return nullptr;
    };
    auto countReal = [&](const BasicBlock &blk) -> int {
        if (!blk.lpHead || !blk.lpTail)
            return 0;
        int c = 0;
        for (int i = blk.lpHead->instructionIndex; i <= blk.lpTail->instructionIndex; ++i)
            if (m_currentFunction->lpLiftedFunction->instructions[i].operation != LiftedOperation::NOP)
                ++c;
        return c;
    };
    auto isBoolLoad = [](const LiftedInstruction *ins) {
        return ins && ins->operands.size() >= 2 && ins->operands[0].type == LiftedOperandType::Register &&
               ins->operands[1].type == LiftedOperandType::ImmediateBool;
    };

    // Fall-through block F: exactly one real instruction, a `LOADB Rd,bF` that jumps over T
    // into the merge M, and reached only from the header.
    const auto &F = blocks[fIdx];
    if (countReal(F) != 1)
        return std::nullopt;
    const LiftedInstruction *fLoad = firstReal(F);
    if (!fLoad || fLoad->operation != LiftedOperation::LOADNJUMP || !isBoolLoad(fLoad))
        return std::nullopt;
    if (F.successors.size() != 1 || F.predecessors.size() != 1 || F.predecessors[0] != headerId)
        return std::nullopt;
    const uint32_t mIdx = F.successors[0];

    // Jump target T: exactly `LOADB Rd,bT` for the same register, falling into M.
    const auto &T = blocks[tIdx];
    if (countReal(T) != 1)
        return std::nullopt;
    const LiftedInstruction *tLoad = firstReal(T);
    if (!tLoad || tLoad->operation != LiftedOperation::LOAD || !isBoolLoad(tLoad))
        return std::nullopt;
    if (T.successors.size() != 1 || T.successors[0] != mIdx || T.predecessors.size() != 1 || T.predecessors[0] != headerId)
        return std::nullopt;

    const uint8_t reg = fLoad->operands[0].value.reg;
    if (tLoad->operands[0].value.reg != reg)
        return std::nullopt;
    const bool bF = fLoad->operands[1].value.imm.b;
    const bool bT = tLoad->operands[1].value.imm.b;
    if (bF == bT)
        return std::nullopt; // not a true/false split; leave it alone.

    // The merge must be entered only from the two loads, so that `reg` is provably the diamond's boolean; a loop the merge
    // heads comes back to it from inside, past the diamond
    if (mIdx >= blocks.size() ||
        std::ranges::count_if(blocks[mIdx].predecessors, [&](uint32_t pred) { return pred == tIdx || pred == fIdx; }) != 2 ||
        std::ranges::any_of(blocks[mIdx].predecessors, [&](uint32_t pred) {
            return pred != tIdx && pred != fIdx && !BlockDominates(static_cast<int32_t>(mIdx), static_cast<int32_t>(pred));
        }))
        return std::nullopt;
    if (!build)
        return BoolMaterialization{nullptr, mIdx};

    // Only collapse genuine condition jumps; LiftCondition yields BooleanLiteral
    // for opcodes it cannot turn into a comparison/truth test.
    auto cond = LiftCondition(H.lpTail);
    if (!cond || AsLiteral<BooleanLiteralNode>(cond))
        return std::nullopt;

    // Control reaches T directly when the jump is taken (cond true -> bT) and via
    // F when it is not (cond false -> bF). So reg == cond when bT is true, else !cond.
    std::shared_ptr<Expression> value = bT ? cond : InvertCondition(cond);
    // the register holds `true` or `false`, never the value tested
    if (!YieldsBoolean(value))
        value = Fission::MakeShared<IfExpressionNode>(value, Fission::MakeShared<BooleanLiteralNode>(true), Fission::MakeShared<BooleanLiteralNode>(false));

    LiftedOperand target = tLoad->operands[0];
    for (const auto &phi : blocks[mIdx].phiNodes)
        if (phi.operands[0].value.reg == reg)
            target = phi.operands[0];
    const bool isDefined = m_definedRegisters.contains(reg);
    const bool isParameter = reg < m_currentFunction->lpLiftedFunction->lpDeserialized->numparams;
    auto ident = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(ResolveVariableName(target)));

    std::shared_ptr<Statement> assignment;
    if ((target.ssaVersion <= 1 && !isParameter) || !isDefined)
        assignment = Fission::MakeShared<VariableDeclarationNode>(ident, value);
    else
        assignment = Fission::MakeShared<AssignmentStatementNode>(ident, value);
    m_definedRegisters.insert(reg);

    // Consume both boolean loads so block lifting does not re-emit them.
    m_emission.MarkEmitted(fLoad->instructionIndex);
    m_emission.MarkEmitted(tLoad->instructionIndex);

    return BoolMaterialization{assignment, mIdx};
}

std::optional<ASTLifter::ValueChain> ASTLifter::DetectValueChain(uint32_t headerId) {
    const auto &blocks = m_currentFunction->basicBlocks;
    const auto &table = m_currentFunction->loopTable;
    const auto &header = blocks[headerId];
    if (header.bTerminator != BlockTerminator::Conditional || !Decides(header) || !header.lpTail)
        return std::nullopt;
    const int32_t merge = FindMergeBlock(*header.ifStatementTrue, *header.ifStatementFalse);
    if (merge <= static_cast<int32_t>(headerId) || static_cast<size_t>(merge) >= blocks.size())
        return std::nullopt;
    ValueChain chain;
    chain.header = headerId;
    chain.join = static_cast<uint32_t>(merge);
    const auto &join = blocks[chain.join];
    const LiftedInstruction *joined = nullptr;
    for (const auto &phi : join.phiNodes)
        if (m_livePhis.contains(&phi)) {
            if (joined || phi.operands[0].type != LiftedOperandType::Register)
                return std::nullopt;
            joined = &phi;
        }
    if (!joined)
        return std::nullopt;

    // where an edge goes besides a block: out of the chain with a truthy value, with a falsy one, or never
    constexpr uint32_t kTruthy = InvalidBlockId - 1, kFalsy = InvalidBlockId - 2, kNever = InvalidBlockId - 3;
    struct Node {
        uint32_t yes, no;
        size_t term;
    };
    std::map<uint32_t, Node> nodes;
    boost::unordered_flat_map<uint32_t, uint32_t> entries;
    std::vector<uint32_t> pending;
    const auto valueInto = [&](uint32_t from) -> const LiftedOperand * {
        const auto at = std::ranges::find(join.predecessors, from);
        const auto input = static_cast<size_t>(at - join.predecessors.begin()) + 1;
        return at != join.predecessors.end() && input < joined->operands.size() && joined->operands[input].type == LiftedOperandType::Register
                   ? &joined->operands[input]
                   : nullptr;
    };
    // the write of `value` in block `id` when only the join and the block's own test read it
    const auto writeIn = [&](const LiftedOperand &value, uint32_t id) -> const LiftedInstruction * {
        const auto *write = m_currentFunction->GetDefinition(value);
        if (!write || write->operation == LiftedOperation::PHI || BlockOf(write) != static_cast<int32_t>(id) || write->operands.empty() ||
            write->operation == LiftedOperation::NEWCLOSURE || write->operation == LiftedOperation::DUPCLOSURE || write->operation == LiftedOperation::NEWCLASS)
            return nullptr;
        const SSARef ref{static_cast<uint8_t>(value.value.reg), value.ssaVersion};
        const auto made = m_defsByInstruction.find(write);
        const auto users = m_currentFunction->users.find(ref);
        if (made == m_defsByInstruction.end() || made->second.size() != 1 || m_referenceCapturedValues.contains(ref) ||
            users == m_currentFunction->users.end() || !std::ranges::all_of(users->second, [&](const LiftedInstruction *user) {
                return user == joined || user == blocks[id].lpTail || (user->operation == LiftedOperation::PHI && !m_livePhis.contains(user));
            }))
            return nullptr;
        return write;
    };
    const auto joins = [&](const LiftedInstruction &write) {
        return std::ranges::contains(m_currentFunction->users.find(m_defsByInstruction.at(&write).front())->second, joined);
    };
    const auto constantOf = [](const LiftedInstruction &write) -> std::optional<bool> {
        if ((write.operation != LiftedOperation::LOAD && write.operation != LiftedOperation::LOADNJUMP) || write.operands.size() < 2)
            return std::nullopt;
        return write.operands[1].type == LiftedOperandType::ImmediateBool ? std::optional{write.operands[1].value.imm.b} : std::nullopt;
    };
    const auto jumpsOn = [&](const BasicBlock &block) { return block.bTerminator != BlockTerminator::Conditional && block.successors.size() == 1; };
    bool jumps = false, shortens = false;
    std::set<uint32_t> region{headerId};
    // Everything a block does is the value it writes or part of its test. The header may do more ahead of its value.
    const auto onlyWrites = [&](uint32_t id, const LiftedInstruction *write) {
        const auto &block = blocks[id];
        for (const auto *inst = block.lpHead; inst && inst <= block.lpTail; ++inst) {
            const bool ends = inst == block.lpTail && (block.bTerminator == BlockTerminator::Conditional || inst->operation == LiftedOperation::JUMP);
            if (ends || inst == write || inst->operation == LiftedOperation::NOP || inst->operation == LiftedOperation::PHI || RendersInline(inst))
                continue;
            if (id != headerId || (write && inst > write && !constantOf(*write)))
                return false;
        }
        if (write && id == headerId)
            chain.headerValues.push_back(write);
        if (write && joins(*write)) {
            // the plainest write is lifted a second time for its variable
            const auto plainness = [](const LiftedInstruction &at) {
                return at.operation == LiftedOperation::LOAD || at.operation == LiftedOperation::LOADNJUMP ? 2 : at.operation == LiftedOperation::MOVE;
            };
            if (!chain.write || plainness(*write) > plainness(*chain.write))
                chain.write = write;
        }
        return true;
    };
    // blocks whose constant is a term of its own: `a and false`
    std::set<uint32_t> spelled;
    std::map<uint32_t, bool> constants;
    // the block an edge comes to, or how it leaves the chain
    const auto follow = [&](uint32_t from, uint32_t target, bool truthy, bool compares, const LiftedInstruction *&write) -> std::optional<uint32_t> {
        // a comparison is the boolean it leaves with; another value is one only once negated
        const auto leaves = [&](bool constant) { return compares || constant != truthy; };
        if (target == chain.join) {
            shortens = true;
            const auto *value = valueInto(from);
            if (!value)
                return std::nullopt;
            const auto &tested = blocks[from].lpTail->operands[0];
            if (!compares && tested.value.reg == value->value.reg && tested.ssaVersion == value->ssaVersion) {
                // `if not (b and a) then a = c end`: a later test of what the variable held before is no term of its new value
                if (const auto *made = m_currentFunction->GetDefinition(tested); from != headerId && (!made || BlockOf(made) != static_cast<int32_t>(from)))
                    return std::nullopt;
                return truthy ? kTruthy : kFalsy;
            }
            write = writeIn(*value, from);
            const auto constant = write ? constantOf(*write) : std::nullopt;
            if (!constant || !leaves(*constant))
                return std::nullopt;
            return *constant ? kTruthy : kFalsy;
        }
        if (target <= from || target > chain.join)
            return std::nullopt;
        if (jumpsOn(blocks[target]) && blocks[target].successors.front() == chain.join)
            if (const auto *value = valueInto(target))
                if (const auto *made = writeIn(*value, target))
                    if (const auto constant = constantOf(*made); constant && !leaves(*constant))
                        spelled.insert(target);
        if (++entries[target] == 1)
            pending.push_back(target);
        return target;
    };
    pending.push_back(headerId);
    while (!pending.empty()) {
        const uint32_t id = pending.back();
        pending.pop_back();
        const auto &block = blocks[id];
        if (id != headerId) {
            if ((block.bType != BlockType::Standard && block.bType != BlockType::IfHeader) || !block.lpHead || !block.lpTail || EndsOpenPass(id) ||
                table.LoopOf(id) != table.LoopOf(headerId) || std::ranges::any_of(block.phiNodes, [&](const auto &phi) { return m_livePhis.contains(&phi); }))
                return std::nullopt;
            region.insert(id);
        }
        const LiftedInstruction *write = nullptr;
        ValueChain::Term term;
        Node node{kTruthy, kFalsy, chain.terms.size()};
        if (jumpsOn(block)) {
            const auto *value = block.successors.front() == chain.join ? valueInto(id) : nullptr;
            write = value ? writeIn(*value, id) : nullptr;
            if (!write)
                return std::nullopt;
            jumps |= block.lpTail->operation == LiftedOperation::JUMP;
            term.value = value;
            term.written = true;
            if (const auto constant = constantOf(*write))
                constants.emplace(id, *constant);
            if (write->operation == LiftedOperation::NEWTABLE || write->operation == LiftedOperation::DUPTABLE)
                node.no = kNever;
            else if (write->operation == LiftedOperation::LOAD || write->operation == LiftedOperation::LOADNJUMP) {
                const bool falsy = write->operands[1].type == LiftedOperandType::ImmediateNil || constantOf(*write) == std::optional{false};
                (falsy ? node.yes : node.no) = kNever;
            }
        } else {
            if (!Decides(block))
                return std::nullopt;
            uint32_t yes = *block.ifStatementTrue, no = *block.ifStatementFalse;
            const auto operation = block.lpTail->operation;
            const bool compares = operation != LiftedOperation::JUMPIF && operation != LiftedOperation::JUMPIFNOT;
            if (compares && operation != LiftedOperation::JUMPIFEQ && operation != LiftedOperation::JUMPIFLE && operation != LiftedOperation::JUMPIFLT &&
                operation != LiftedOperation::JUMPIFNOTEQ && operation != LiftedOperation::JUMPIFNOTLE && operation != LiftedOperation::JUMPIFNOTLT &&
                operation != LiftedOperation::JUMPXEQK)
                return std::nullopt;
            if (compares) {
                term.test = block.lpTail;
            } else {
                term.value = &block.lpTail->operands[0];
                if (term.value->type != LiftedOperandType::Register)
                    return std::nullopt;
                if (operation == LiftedOperation::JUMPIFNOT)
                    std::swap(yes, no);
                write = writeIn(*term.value, id);
                // one the program kept in a local is read from there
                if (write && !joins(*write) && !ShouldInline(write))
                    write = nullptr;
                term.written = write != nullptr;
            }
            const LiftedInstruction *constant = nullptr;
            // the body laid out next is looked at first: one with statements ends the walk
            const bool yesFirst = yes > no;
            const auto first = follow(id, yesFirst ? yes : no, yesFirst, compares, constant);
            const auto second = first ? follow(id, yesFirst ? no : yes, !yesFirst, compares, constant) : std::nullopt;
            if (!second || (constant && write && constant != write))
                return std::nullopt;
            node.yes = yesFirst ? *first : *second;
            node.no = yesFirst ? *second : *first;
            if (constant)
                write = constant;
        }
        if (!onlyWrites(id, write))
            return std::nullopt;
        // `a and b` jumps on the test failed
        if (term.test && NegatedJump(*term.test)) {
            term.inverted = true;
            std::swap(node.yes, node.no);
        }
        chain.terms.push_back(std::move(term));
        nodes.emplace(id, node);
    }
    for (const auto &[id, constant] : constants)
        if (!spelled.contains(id)) {
            for (auto &[_, node] : nodes)
                for (uint32_t *way : {&node.yes, &node.no})
                    if (*way == id)
                        *way = constant ? kTruthy : kFalsy;
            nodes.erase(id);
            entries.erase(id);
        }
    // what a test leaves with tells which way round it is written
    for (auto &[_, node] : nodes)
        if (node.yes == kFalsy || node.no == kTruthy) {
            chain.terms[node.term].inverted = !chain.terms[node.term].inverted;
            std::swap(node.yes, node.no);
        }
    // arms that all jump to the join are the ones of an `if` statement
    if (!chain.write || (jumps && !shortens) || std::ranges::none_of(entries, [](const auto &entry) { return entry.second > 1; }))
        return std::nullopt;
    for (const uint32_t id : region)
        if (id != headerId && std::ranges::any_of(blocks[id].predecessors, [&](uint32_t pred) {
                return !region.contains(pred) && (pred >= blocks.size() || blocks[pred].bType != BlockType::Dead);
            }))
            return std::nullopt;
    // a variable that opens inside is one of its own: `local x = a; if x then x = b end`
    const int32_t opens = header.lpTail->instructionIndex, closes = join.lpHead ? join.lpHead->instructionIndex : opens;
    if (std::ranges::any_of(m_currentFunction->lpLiftedFunction->lpDeserialized->locvars, [&](const LuauLocalVar &local) {
            return local.reg == joined->operands[0].value.reg && opens < static_cast<int32_t>(local.startpc) && static_cast<int32_t>(local.startpc) < closes;
        }))
        return std::nullopt;

    // A block one test comes to, which shares one of that test's ways out, is the right side of an `and` or `or`. What follows a test
    // is folded before it.
    const auto combine = [&](Node &x, size_t y, bool isAnd, bool invert) {
        const auto nests = [&](size_t at) { return chain.terms[at].last.empty() || chain.terms[at].inverted || chain.terms[at].isAnd != isAnd; };
        if (invert)
            chain.terms[x.term].inverted = !chain.terms[x.term].inverted;
        if (nests(y)) {
            chain.terms.push_back({nullptr, nullptr, false, isAnd, false, {y}});
            y = chain.terms.size() - 1;
        }
        auto &terms = chain.terms[y].last;
        if (nests(x.term))
            terms.push_back(x.term);
        else
            terms.insert(terms.end(), chain.terms[x.term].last.begin(), chain.terms[x.term].last.end());
        x.term = y;
    };
    const auto fold = [&](Node &x, bool onYes) {
        const uint32_t next = onYes ? x.yes : x.no, other = onYes ? x.no : x.yes;
        const auto found = nodes.find(next);
        if (found == nodes.end() || entries[next] != 1)
            return false;
        const Node y = found->second;
        // `x and y` fails where either does, `x or y` holds where either does
        const uint32_t same = onYes ? y.no : y.yes, opposite = onYes ? y.yes : y.no;
        const bool plain = same == other || same == kNever;
        if (!plain && opposite != other && opposite != kNever)
            return false;
        if ((plain ? same : opposite) != kNever && entries.contains(other))
            --entries[other];
        combine(x, y.term, plain == onYes, !plain);
        const uint32_t past = plain ? opposite : same;
        // with `x` negated, its two ways trade places
        const bool otherIsNo = plain == onYes;
        x.yes = otherIsNo ? past : other;
        x.no = otherIsNo ? other : past;
        nodes.erase(found);
        return true;
    };
    for (auto it = nodes.end(); it != nodes.begin();) {
        --it;
        const uint32_t id = it->first;
        while (fold(it->second, true) || fold(it->second, false)) {
        }
        it = nodes.find(id);
    }
    if (nodes.size() != 1)
        return std::nullopt;
    const auto &whole = nodes.begin()->second;
    const bool straight = (whole.yes == kTruthy || whole.yes == kNever) && (whole.no == kFalsy || whole.no == kNever);
    if (!straight && (whole.yes != kFalsy || whole.no != kTruthy))
        return std::nullopt;
    chain.root = whole.term;
    if (!straight)
        chain.terms[chain.root].inverted = !chain.terms[chain.root].inverted;
    region.erase(headerId);
    chain.blocks.assign(region.begin(), region.end());
    return chain;
}

std::shared_ptr<Expression> ASTLifter::LiftValueChain(const ValueChain &chain) {
    std::vector<std::shared_ptr<Expression>> built(chain.terms.size());
    std::vector<size_t> pending{chain.root};
    while (!pending.empty()) {
        const size_t at = pending.back();
        const auto &term = chain.terms[at];
        if (term.last.empty()) {
            built[at] = term.test ? LiftCondition(term.test) : LiftExpression(*term.value, term.written);
        } else {
            const auto size = pending.size();
            // the first term is lifted first
            for (const size_t inner : term.last)
                if (!built[inner])
                    pending.push_back(inner);
            if (pending.size() != size)
                continue;
            for (auto inner = term.last.rbegin(); inner != term.last.rend(); ++inner)
                built[at] = built[at] ? Fission::MakeShared<BinaryExpressionNode>(term.isAnd ? "and" : "or", built[at], built[*inner]) : built[*inner];
        }
        if (term.inverted)
            built[at] = InvertCondition(built[at]);
        pending.pop_back();
    }
    return built[chain.root];
}

// `name` is the rendered spelling a debug local bound to `rendered` can take: the name itself, or the
// name with the pass's numeric shadow suffix (`n5_2`).
static bool RendersAsDebugLocal(std::string_view name, std::string_view rendered) {
    if (name == rendered)
        return true;
    return name.size() > rendered.size() + 1 && name.starts_with(rendered) && name[rendered.size()] == '_' &&
           std::ranges::all_of(name.substr(rendered.size() + 1), [](char c) { return c >= '0' && c <= '9'; });
}

// whether a merge past a loop, or past the arms of the test `header` ends in, is a recorded local that opens after it, in a register an older
// local held; what is written for the merge from there on then assigns the declaration ahead of the loop or the test
bool ASTLifter::MergeOpensRecordedLocal(const SSARef &merged, uint32_t header, bool pastTest) {
    const auto *head = pastTest ? m_currentFunction->basicBlocks[header].lpTail : m_currentFunction->basicBlocks[header].lpHead;
    if (!head || IsTemporary(merged))
        return false;
    const std::string name = m_currentFunction->GetVarName(merged.regIndex, merged.version);
    bool opens = false;
    for (const auto &local : m_currentFunction->lpLiftedFunction->lpDeserialized->locvars)
        if (local.reg == merged.regIndex && !local.varname.empty() && RendersAsDebugLocal(name, m_currentFunction->DebugLocalName(local.varname))) {
            if (local.startpc <= head->instructionIndex && head->instructionIndex < local.endpc)
                return false;
            opens = true;
        }
    const auto joined = opens ? JoinedFrom(merged, static_cast<int32_t>(header), head->instructionIndex) : std::nullopt;
    if (!joined)
        return false;
    for (const int32_t version : *joined)
        m_declaredAhead.insert({merged.regIndex, version});
    return true;
}

// the results of a call statement and whether they are declared there
static std::pair<std::vector<std::shared_ptr<Expression>> *, bool *> CallResults(const std::shared_ptr<Statement> &statement) {
    const auto expression = NodeCast<ExpressionStatementNode>(statement);
    if (const auto call = expression ? NodeCast<CallExpressionNode>(expression->expression) : nullptr)
        return {&call->rets, &call->bIsLocalDeclaration};
    if (const auto call = expression ? NodeCast<NameCallExpressionNode>(expression->expression) : nullptr)
        return {&call->rets, &call->bIsLocalDeclaration};
    return {nullptr, nullptr};
}

static bool NamesVariable(const std::shared_ptr<Expression> &expression, const std::string &name) {
    const auto variable = NodeCast<IdentifierExpressionNode>(expression);
    return variable && variable->identifier && variable->identifier->name == name;
}

std::vector<std::shared_ptr<Statement>> ASTLifter::BindValueChain(const ValueChain &chain) {
    BasicBlock block = m_currentFunction->basicBlocks[BlockOf(chain.write)];
    block.lpHead = block.lpTail = &m_currentFunction->lpLiftedFunction->instructions[chain.write->instructionIndex];
    auto bound = EmitBlockInstructions(block, true);
    // what another walk or the write just lifted rendered is rendered again
    const auto reopen = [&](const LiftedInstruction *from, const LiftedInstruction *to) {
        for (; from && from <= to; ++from)
            m_emission.Reopen(from->instructionIndex);
    };
    const auto &header = m_currentFunction->basicBlocks[chain.header];
    for (const auto *inst = header.lpHead; inst && inst <= header.lpTail; ++inst)
        if (std::ranges::contains(chain.headerValues, inst) || RendersInline(inst))
            reopen(inst, inst);
    for (const uint32_t id : chain.blocks)
        reopen(m_currentFunction->basicBlocks[id].lpHead, m_currentFunction->basicBlocks[id].lpTail);
    if (bound.empty())
        throw Fission::DecompilerError("the value of an and/or chain has no variable");
    const auto value = LiftValueChain(chain);
    auto &statement = bound.back();
    // the variable is not the temporary the flags of the one write describe
    const auto renewed = [](const std::shared_ptr<Expression> &target) {
        if (const auto variable = NodeCast<IdentifierExpressionNode>(target)) {
            const auto written = variable->identifier;
            variable->identifier = Fission::MakeShared<Identifier>(written->name);
            variable->identifier->bCopiedMerge = written->bCopiedMerge;
            variable->identifier->outlivedLoops = written->outlivedLoops;
        }
    };
    if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
        declaration->value = value;
        renewed(declaration->identifier);
    } else if (const auto assignment = NodeCast<AssignmentStatementNode>(statement)) {
        assignment->right = value;
        renewed(assignment->left);
    } else if (const auto [results, declares] = CallResults(statement); results && results->size() == 1) {
        if (*declares)
            statement = Fission::MakeShared<VariableDeclarationNode>(results->front(), value);
        else
            statement = Fission::MakeShared<AssignmentStatementNode>(results->front(), value);
    } else {
        throw Fission::DecompilerError("the value of an and/or chain has no variable");
    }
    return bound;
}

// The loops a block is written in, the outer ones first. An arm that leaves a loop is written inside it.
const std::vector<uint32_t> &ASTLifter::WrittenLoopsAround(int32_t block) {
    static const std::vector<uint32_t> none;
    EnsureDominatorIntervals();
    const auto &table = m_currentFunction->loopTable;
    std::vector<int32_t> pending;
    while (block >= 0 && !m_writtenLoops.contains(block)) {
        pending.push_back(block);
        const auto info = m_dominators->find(block);
        block = info == m_dominators->end() || info->second.idom == block ? -1 : info->second.idom;
    }
    for (; !pending.empty(); pending.pop_back()) {
        std::vector<uint32_t> around;
        if (block >= 0)
            for (const uint32_t loop : m_writtenLoops.at(block))
                if (table.loops[loop].follow != static_cast<uint32_t>(pending.back()))
                    around.push_back(loop);
        block = pending.back();
        // an arm that leaves a loop is no part of it for the table, so a loop there has another parent
        std::vector<uint32_t> entered;
        for (uint32_t loop = table.LoopOf(static_cast<uint32_t>(block)); loop != Fission::LoopTable::kNone;
             loop = table.loops[loop].parent.value_or(Fission::LoopTable::kNone))
            if (!std::ranges::contains(around, loop))
                entered.push_back(loop);
        around.insert(around.end(), entered.rbegin(), entered.rend());
        m_writtenLoops.emplace(block, std::move(around));
    }
    return block < 0 ? none : m_writtenLoops.at(block);
}

// whether a pass of this loop, and not of one within it, ends the variable in `reg`
bool ASTLifter::EndsWithPass(int32_t reg, uint32_t loop) {
    const auto &table = m_currentFunction->loopTable;
    const uint32_t header = table.loops[loop].header;
    const auto merged = std::ranges::find(m_loops, header, &LoopBody::header);
    if (merged == m_loops.end())
        return false;
    const auto index = static_cast<uint32_t>(merged - m_loops.begin());
    const auto &closes = m_currentFunction->lpLiftedFunction->upvalueCloses;
    for (auto close = ClosesFrom(std::get<0>(LoopSpanOf(index))); close != closes.end(); ++close) {
        if (m_closesSorted && close->first > PassEndOf(index))
            break;
        if (close->second > reg || !ClosesInPass(close->first, index))
            continue;
        // `while` within `repeat` may share its header
        const auto &around = WrittenLoopsAround(BlockOf(&m_currentFunction->lpLiftedFunction->instructions[static_cast<size_t>(close->first)]));
        const auto own = std::ranges::find_if(around.rbegin(), around.rend(), [&](const uint32_t other) { return table.loops[other].header == header; });
        if (own == around.rend() || *own == loop)
            return true;
    }
    return false;
}

// whether a write in an arm that leaves the loop opens a variable that is over before the arm gets out
bool ASTLifter::EndsWithArm(const SSARef &value, int32_t block, uint32_t loop) {
    const auto &blocks = m_currentFunction->basicBlocks;
    if (block < 0 || !m_referenceCaptureStarts.contains(value))
        return false;
    const auto &table = m_currentFunction->loopTable;
    for (uint32_t at = table.LoopOf(static_cast<uint32_t>(block)); at != Fission::LoopTable::kNone;
         at = table.loops[at].parent.value_or(Fission::LoopTable::kNone))
        if (at == loop)
            return false;
    if (const auto older = ReachingVersion(value, block); older && m_referenceCapturedValues.contains({value.regIndex, *older}))
        return false;
    std::vector<int32_t> pending{block};
    boost::unordered_flat_set<int32_t> seen{block};
    while (!pending.empty()) {
        const auto &at = blocks[static_cast<size_t>(pending.back())];
        pending.pop_back();
        const int32_t from = at.lpHead ? at.lpHead->instructionIndex : 0, to = at.lpTail ? at.lpTail->instructionIndex : -1;
        const auto &closes = m_currentFunction->lpLiftedFunction->upvalueCloses;
        if (std::any_of(ClosesFrom(from), closes.end(), [&](const auto &close) {
                return close.first >= from && close.first <= to && close.second <= value.regIndex;
            }))
            continue;
        for (const uint32_t next : at.successors) {
            if (next >= blocks.size() || !std::ranges::contains(WrittenLoopsAround(static_cast<int32_t>(next)), loop))
                return false;
            if (seen.insert(static_cast<int32_t>(next)).second)
                pending.push_back(static_cast<int32_t>(next));
        }
    }
    return true;
}

void ASTLifter::MarkSharedWrites(const std::vector<std::shared_ptr<Statement>> &statements) {
    if (m_referenceCapturedValues.empty())
        return;
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    for (const auto &statement : statements) {
        if (!statement || statement->originPc < 0 || static_cast<size_t>(statement->originPc) >= instructions.size())
            continue;
        std::vector<std::shared_ptr<Expression>> targets;
        if (const auto assignment = NodeCast<AssignmentStatementNode>(statement))
            targets = {assignment->left};
        else if (const auto declaration = NodeCast<VariableDeclarationNode>(statement))
            targets = {declaration->identifier};
        else if (const auto results = CallResults(statement).first)
            targets = *results;
        const auto *write = &instructions[static_cast<size_t>(statement->originPc)];
        const auto made = targets.empty() ? m_defsByInstruction.end() : m_defsByInstruction.find(write);
        if (made == m_defsByInstruction.end())
            continue;
        for (const auto &value : made->second) {
            if (!m_referenceCapturedValues.contains(value))
                continue;
            const auto around = WrittenLoopsAround(BlockOf(write));
            int16_t outlived = 0;
            for (const uint32_t loop : around | std::views::reverse) {
                if (EndsWithPass(value.regIndex, loop) || EndsWithArm(value, BlockOf(write), loop))
                    break;
                ++outlived;
            }
            const std::string name = ResolveVariableName({LiftedOperandType::Register, {value.regIndex}, value.version}, false);
            for (const auto &target : targets)
                if (NamesVariable(target, name))
                    NodeAs<IdentifierExpressionNode>(target)->identifier->outlivedLoops = outlived;
        }
    }
}

bool ASTLifter::ResultNamed(const std::shared_ptr<Statement> &statement, const std::string &name) {
    const auto [results, declares] = CallResults(statement);
    return results && (*declares || results->size() == 1) && std::ranges::any_of(*results, [&](const auto &result) { return NamesVariable(result, name); });
}

size_t ASTLifter::AssignResults(std::vector<std::shared_ptr<Statement>> &statements, size_t at, const std::string &name) {
    if (!ResultNamed(statements[at], name))
        return 0;
    const auto [results, declares] = CallResults(statements[at]);
    *declares = false;
    std::vector<std::shared_ptr<Statement>> others;
    for (const auto &result : *results)
        if (!NamesVariable(result, name))
            others.push_back(
                Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(NodeCast<IdentifierExpressionNode>(result)->identifier->name))
            );
    statements.insert(statements.begin() + static_cast<std::ptrdiff_t>(at), others.begin(), others.end());
    return others.size();
}

// what an older local around `block` that has the value's name, and is another variable, means for the value
ASTLifter::NameAhead ASTLifter::HeldNameAhead(const SSARef &value, int32_t block) {
    // two locals of one recorded name are told apart by their registers and ranges
    if (!m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty() && !IsTemporary(value))
        return NameAhead::Free;
    auto ahead = NameAhead::Free;
    const auto name = m_currentFunction->GetVarName(value.regIndex, value.version);
    for (const int32_t version : OlderValuesOf(value.regIndex).versions) {
        if (version >= value.version)
            break;
        const SSARef older{value.regIndex, version};
        const auto *definition = m_currentFunction->GetDefinition({LiftedOperandType::Register, {value.regIndex}, version});
        const int32_t there = definition ? DefinitionBlock(definition) : -1;
        // an expression's value kept in a statement of its own has a name too
        const bool written = definition && (definition->operation == LiftedOperation::PHI ? m_livePhis.contains(definition) : !ShouldInline(definition));
        if (!written || there < 0 || there == block || !BlockDominates(there, block) || m_currentFunction->GetVarName(value.regIndex, version) != name)
            continue;
        ahead = NameAhead::Dead;
        if (const auto readers = m_currentFunction->users.find(older);
            readers != m_currentFunction->users.end() && std::ranges::any_of(readers->second, [&](const LiftedInstruction *reader) {
                return (reader->operation != LiftedOperation::PHI || m_livePhis.contains(reader)) && BlockDominates(block, DefinitionBlock(reader));
            }))
            return NameAhead::Read;
    }
    return ahead;
}

// A local written inside the branch, on every way to the join, and read from the join on is declared ahead of the branch: a captured one, and
// one whose name an older local has (the declaration hoister sees to the others). True when another value goes past the join and one arm
// never ends: the other one then belongs behind the branch.
bool ASTLifter::HoistOutlivingLocals(uint32_t header, uint32_t join, const IfStatementNode &branch, std::vector<std::shared_ptr<Statement>> &nodes) {
    const auto &blocks = m_currentFunction->basicBlocks;
    const auto test = static_cast<int32_t>(header), past = static_cast<int32_t>(join);
    if (join >= blocks.size() || !BlockDominates(test, past))
        return false;
    const bool endless = branch.thenBranch && branch.elseBranch && EndsInEndlessLoop(branch.thenBranch) != EndsInEndlessLoop(branch.elseBranch);
    bool apart = false;
    const auto consider = [&](const SSARef &value) {
        const bool captured = m_valueCapturedValues.contains(value) || m_referenceCapturedValues.contains(value);
        const auto readers = m_currentFunction->users.find(value);
        if ((!captured && apart) || readers == m_currentFunction->users.end() || std::ranges::none_of(readers->second, [&](const LiftedInstruction *reader) {
                return (reader->operation != LiftedOperation::PHI || m_livePhis.contains(reader)) && BlockDominates(past, DefinitionBlock(reader));
            }))
            return;
        if (endless) {
            apart = true;
            return;
        }
        const auto ahead = captured ? NameAhead::Dead : HeldNameAhead(value, test);
        if (ahead == NameAhead::Free)
            return;
        const std::string name = m_currentFunction->GetVarName(value.regIndex, value.version);
        bool found = false;
        for (const auto &arm : {branch.thenBranch, branch.elseBranch})
            if (arm)
                found |= AssignInstead(arm->body, name);
        // the branch still reads the older one: they stay one variable, as they are one register
        if (!found || ahead == NameAhead::Read)
            return;
        nodes.push_back(Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(name)));
        m_definedRegisters.insert(value.regIndex);
    };
    for (auto at = m_dominators->find(past); at != m_dominators->end() && at->second.idom >= 0 && at->second.idom != test && at->second.idom != at->first;) {
        const auto &block = blocks[at->second.idom];
        for (const auto &phi : block.phiNodes)
            if (m_livePhis.contains(&phi))
                consider({static_cast<uint8_t>(phi.operands[0].value.reg), phi.operands[0].ssaVersion});
        for (const auto *inst = block.lpHead; inst && inst <= block.lpTail; ++inst)
            if (const auto defs = m_defsByInstruction.find(inst); defs != m_defsByInstruction.end() && !ShouldInline(inst))
                std::ranges::for_each(defs->second, consider);
        at = m_dominators->find(at->second.idom);
    }
    return apart;
}

static bool LeavesRegion(const std::vector<std::shared_ptr<Statement>> &body) {
    return !body.empty() && (NodeAs<BreakStatementNode>(body.back()) || NodeAs<ContinueStatementNode>(body.back()) || NodeAs<ReturnStatementNode>(body.back()));
}

void ASTLifter::HoistPhiLocals(
    int32_t mergeIdx, uint32_t stopBlockId, uint32_t headerBlockId, int32_t headerIndex, const std::shared_ptr<IfStatementNode> &ifStmt,
    std::vector<std::shared_ptr<Statement>> &nodes, const boost::unordered_flat_set<int32_t> &definedBeforeBranches, int32_t from, bool passBody
) {
    if (mergeIdx < 0 || mergeIdx >= static_cast<int32_t>(m_currentFunction->basicBlocks.size()))
        return;

    const auto &mergeBlock = m_currentFunction->basicBlocks[mergeIdx];
    if (mergeBlock.phiNodes.empty())
        return;

    // Top-level statements of a branch body; null-safe.
    auto branchBody = [](const std::shared_ptr<BlockStatementNode> &branch) -> std::vector<std::shared_ptr<Statement>> * {
        return branch ? &branch->body : nullptr;
    };

    std::vector<std::vector<std::shared_ptr<Statement>> *> branches;
    if (auto *b = branchBody(ifStmt->thenBranch))
        branches.push_back(b);
    if (auto *b = branchBody(ifStmt->elseBranch))
        branches.push_back(b);

    // Does `block` run before the test? A value produced there is live at the branch and is what the
    // merge names, so it belongs to a binding that already exists.
    const auto dominatesHeader = [&](int32_t block) {
        if (block < 0)
            return false;
        return block == static_cast<int32_t>(headerBlockId) || BlockDominates(block, static_cast<int32_t>(headerBlockId));
    };

    // Names this block already declares: a second `local` of the same name would shadow the first.
    std::optional<std::unordered_set<std::string>> declared;
    const auto declaredInBlock = [&]() -> std::unordered_set<std::string> & {
        if (!declared) {
            declared.emplace();
            for (const auto &stmt : nodes)
                if (const auto decl = NodeCast<VariableDeclarationNode>(stmt))
                    if (const auto ident = NodeCast<IdentifierExpressionNode>(decl->identifier); ident && ident->identifier)
                        declared->insert(ident->identifier->name);
        }
        return *declared;
    };

    for (const auto &phi : mergeBlock.phiNodes) {
        if (phi.operands.empty() || phi.operands[0].type != LiftedOperandType::Register)
            continue;
        // without debug locals every arm write of a register shares its name; a merge nothing reads joins none of them
        if (m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty() && !m_livePhis.contains(&phi))
            continue;

        const int32_t reg = phi.operands[0].value.reg;
        const SSARef merged{static_cast<uint8_t>(reg), phi.operands[0].ssaVersion};
        std::string name = m_currentFunction->GetVarName(reg, phi.operands[0].ssaVersion);
        if (name.empty())
            name = std::format("v{}", reg);

        const auto named = [&](const std::shared_ptr<Expression> &expression) {
            const auto ident = NodeCast<IdentifierExpressionNode>(expression);
            return ident && ident->identifier && ident->identifier->name == name;
        };
        const auto declaration = [&](const std::shared_ptr<Statement> &stmt) -> std::shared_ptr<VariableDeclarationNode> {
            const auto decl = NodeCast<VariableDeclarationNode>(stmt);
            return decl && named(decl->identifier) ? decl : nullptr;
        };
        // what an inner branch of an arm writes last goes to the merge too, unless it leaves there
        const auto assignLast = [&](const auto &self, std::vector<std::shared_ptr<Statement>> &body, bool inner) -> void {
            bool written = false;
            for (size_t at = body.size(); at-- > 0;) {
                if (const auto decl = declaration(body[at])) {
                    if (inner && decl->value)
                        body[at] = Fission::MakeShared<AssignmentStatementNode>(decl->identifier, decl->value);
                    else if (inner)
                        body.erase(body.begin() + static_cast<std::ptrdiff_t>(at));
                    return;
                }
                if (const auto [results, declares] = CallResults(body[at]); results && std::ranges::any_of(*results, named)) {
                    if (*declares) {
                        if (inner)
                            AssignResults(body, at, name);
                        return;
                    }
                    written = true;
                } else if (const auto *store = NodeAs<AssignmentStatementNode>(body[at]); store && named(store->left))
                    written = true;
                else if (const auto *branch = NodeAs<IfStatementNode>(body[at]); branch && !written) {
                    for (const auto &arm : {branch->thenBranch, branch->elseBranch})
                        if (arm && !LeavesRegion(arm->body))
                            self(self, arm->body, true);
                }
            }
        };
        if (m_livePhis.contains(&phi))
            for (auto *body : branches)
                if (!LeavesRegion(*body))
                    assignLast(assignLast, *body, false);
        const bool armsDeclare = std::ranges::any_of(branches, [&](const auto *body) {
            return std::ranges::any_of(*body, [&](const std::shared_ptr<Statement> &stmt) { return declaration(stmt) || ResultNamed(stmt, name); });
        });

        // Declare only new branch-local merges. Existing outer bindings and enclosing stop-block phis
        // must keep their owning scope or branch declarations will shadow the value seen after the merge.
        const bool untracked =
            m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty() || IsTemporary({static_cast<uint8_t>(reg), phi.operands[0].ssaVersion});
        // a cell every pass closes, first written here, is a local of the pass
        const auto startsInPass = [&] {
            const auto loop = InnermostLoopOf(static_cast<int32_t>(headerBlockId));
            if (!passBody || !untracked || !loop || !m_referenceCapturedValues.contains(merged) ||
                !BlockDominates(static_cast<int32_t>(headerBlockId), mergeIdx))
                return false;
            return std::ranges::contains(m_loopsOfBlock[mergeIdx], *loop) && ClosedEachPass(reg, *loop) &&
                   JoinedFrom(merged, static_cast<int32_t>(headerBlockId), from).has_value();
        };
        const bool ofPass = startsInPass(), joinsHere = ofPass || mergeIdx != static_cast<int32_t>(stopBlockId);
        bool hoist = armsDeclare && joinsHere;
        // A phi that consumes a value produced before the test merges into the slot's existing
        // binding (`local x = a or b` keeps the tested `a`), so the arms must keep assigning it.
        const bool mergesPriorValue = std::any_of(phi.operands.begin() + 1, phi.operands.end(), [&](const LiftedOperand &operand) {
            const auto *definition = operand.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(operand) : nullptr;
            const bool own = definition && definition->operation != LiftedOperation::PHI && definition->instructionIndex >= from;
            return definition && !own && dominatesHeader(DefinitionBlock(definition));
        });
        if ((hoist || (untracked && joinsHere)) && definedBeforeBranches.contains(reg)) {
            // The register slot already holds a value from an enclosing scope, but that alone does not
            // prove the merge targets the same binding: the allocator recycles dead slots, so the
            // enclosing value may be an unrelated temporary (`v28`) while the branch declarations open
            // a *new* debug local in the same slot (`n211`). Converting those declarations to
            // assignments while suppressing the hoist leaks them to a global. The debug local that
            // supplies the merged name gives the answer: if it was already open when the test ran, the
            // name is the enclosing binding and the arms must assign it; if it opens with the branch,
            // the name is new here and its declaration has to be hoisted.
            bool nameOpenBeforeTest = false;
            bool nameNamesAJoint = false;
            for (const auto &local : m_currentFunction->lpLiftedFunction->lpDeserialized->locvars) {
                if (local.reg != reg || local.varname.empty())
                    continue;
                if (!RendersAsDebugLocal(name, m_currentFunction->DebugLocalName(local.varname)))
                    continue;
                nameNamesAJoint = true;
                nameOpenBeforeTest |= headerIndex >= 0 && local.startpc <= headerIndex && headerIndex < local.endpc;
            }
            // the arms store to a bare `local` declared ahead of the test
            const auto fillsDeclaration = [&] {
                const auto held = ReachingVersion({merged.regIndex, std::numeric_limits<int32_t>::max()}, static_cast<int32_t>(headerBlockId));
                const auto *standing = held ? m_currentFunction->GetDefinition({LiftedOperandType::Register, {static_cast<uint8_t>(reg)}, *held}) : nullptr;
                return (UnreadNilDeclaration(standing) || UnreadInitializer(standing)) && OutlivesItsLoops(standing, static_cast<int32_t>(headerBlockId));
            };
            // without debug locals the slot's earlier values say whether a binding still holds it
            if (untracked)
                hoist = !mergesPriorValue && !NamedInBranch(merged.regIndex, headerBlockId, from) && !fillsDeclaration() &&
                        (ofPass || !OlderLocalEncloses(merged, static_cast<int32_t>(headerBlockId)) ||
                         MergeStartsLocal(merged, static_cast<int32_t>(headerBlockId), from));
            else
                hoist = nameNamesAJoint && !nameOpenBeforeTest && !mergesPriorValue && !declaredInBlock().contains(name);
        }
        // a captured local's arms assign it
        const auto assigns = [&](const auto &self, const std::vector<std::shared_ptr<Statement>> &body) -> bool {
            return std::ranges::any_of(body, [&](const std::shared_ptr<Statement> &stmt) {
                if (const auto store = NodeCast<AssignmentStatementNode>(stmt); (store && named(store->left)) || ResultNamed(stmt, name))
                    return true;
                bool below = false;
                if (NodeCast<IfStatementNode>(stmt))
                    ForEachChildBlock(stmt, [&](std::vector<std::shared_ptr<Statement>> &inner) { below = below || self(self, inner); });
                return below;
            });
        };
        if (!hoist && untracked && !definedBeforeBranches.contains(reg) && joinsHere &&
            std::ranges::any_of(branches, [&](const auto *body) { return assigns(assigns, *body); }))
            hoist = JoinedFrom(merged, static_cast<int32_t>(headerBlockId), from).has_value();
        // the arms write a local that is recorded from the merge on
        if (!hoist && !untracked && !mergesPriorValue && mergeIdx != static_cast<int32_t>(stopBlockId) && !declaredInBlock().contains(name) &&
            std::ranges::any_of(branches, [&](const auto *body) { return assigns(assigns, *body); })) {
            const auto ofName = [&](const LuauLocalVar &local) {
                return local.reg == reg && !local.varname.empty() && RendersAsDebugLocal(name, m_currentFunction->DebugLocalName(local.varname));
            };
            const auto &locals = m_currentFunction->lpLiftedFunction->lpDeserialized->locvars;
            hoist = std::ranges::any_of(locals, ofName) && JoinedFrom(merged, static_cast<int32_t>(headerBlockId), from) &&
                    std::ranges::none_of(locals, [&](const LuauLocalVar &local) {
                        return ofName(local) && local.startpc <= headerIndex && headerIndex < local.endpc;
                    });
        }
        // a value only some of the routed paths wrote starts here; the tests after the merge decide which of them read it
        const bool starts = !definedBeforeBranches.contains(reg) && mergeIdx != static_cast<int32_t>(stopBlockId) &&
                            mergeBlock.bType != BlockType::LoopHeader && std::ranges::any_of(phi.operands, [](const LiftedOperand &operand) {
                                return operand.type == LiftedOperandType::Register && operand.ssaVersion < 0;
                            });
        // a merge inside an arm can hand on what the register held before the test
        const auto handsOnPrior = [&] {
            std::vector<const LiftedInstruction *> pending{&phi};
            boost::unordered_flat_set<const LiftedInstruction *> seen;
            while (!pending.empty() && seen.size() < 256) {
                const auto *merge = pending.back();
                pending.pop_back();
                if (!seen.insert(merge).second)
                    continue;
                for (const auto &operand : merge->operands | std::views::drop(1)) {
                    const auto *definition = operand.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(operand) : nullptr;
                    if (!definition)
                        continue;
                    const bool joins = definition->operation == LiftedOperation::PHI;
                    if ((joins || definition->instructionIndex < from) && dominatesHeader(DefinitionBlock(definition)))
                        return true;
                    if (joins)
                        pending.push_back(definition);
                }
            }
            return false;
        };
        hoist = (hoist || starts) && !mergesPriorValue && !(untracked && m_livePhis.contains(&phi) && handsOnPrior());
        // A merge value that is tested again by an enclosing short-circuit (`local a = (if c then x else y) or
        // z`) belongs to that expression's binding, which the enclosing statement declares unless all it joins
        // is written from here on. Declaring it at this merge would put the binding inside the inner value's
        // scope, so the outer assignment would read a freshly shadowed local instead of the value computed here.
        if (hoist && !starts) {
            // The tested value can be moved into another register before the test (`or`/`and` on a merged
            // value); follow one move hop so the guard still recognises the short-circuit consumer.
            std::vector<const LiftedInstruction *> pendingUsers;
            if (const auto users = m_currentFunction->users.find(merged); users != m_currentFunction->users.end())
                pendingUsers.assign(users->second.begin(), users->second.end());
            // a value only tested is the whole operand: `if (c and a or b) == 1`
            const bool only = pendingUsers.size() == 1 && pendingUsers.front()->operation == LiftedOperation::JUMPXEQK;
            for (size_t index = 0; index < pendingUsers.size() && index < 16 && hoist && !only; ++index) {
                const auto *user = pendingUsers[index];
                if (user->operation == LiftedOperation::JUMPIF || user->operation == LiftedOperation::JUMPIFNOT ||
                    user->operation == LiftedOperation::JUMPXEQK || user->operation == LiftedOperation::CAPTURE) {
                    hoist = JoinedFrom(merged, static_cast<int32_t>(headerBlockId), from).has_value();
                    break;
                }
                if (user->operation == LiftedOperation::MOVE && !user->operands.empty() && user->operands[0].type == LiftedOperandType::Register) {
                    const SSARef moved{static_cast<uint8_t>(user->operands[0].value.reg), user->operands[0].ssaVersion};
                    if (const auto users = m_currentFunction->users.find(moved); users != m_currentFunction->users.end())
                        pendingUsers.insert(pendingUsers.end(), users->second.begin(), users->second.end());
                }
            }
        }
        // the merge reads what the arms write: a variable declared here, one open already, or one the declaration hoister places over its uses
        if (armsDeclare)
            for (auto *body : branches) {
                std::erase_if(*body, [&](const std::shared_ptr<Statement> &stmt) {
                    const auto decl = declaration(stmt);
                    return decl && !decl->value;
                });
                for (size_t at = 0; at < body->size(); ++at)
                    if (const auto decl = declaration((*body)[at]))
                        (*body)[at] = Fission::MakeShared<AssignmentStatementNode>(decl->identifier, decl->value);
                    else
                        at += AssignResults(*body, at, name);
            }
        if (hoist) {
            auto identifier = Fission::MakeShared<Identifier>(name);
            // read by one copy down alone, it is the value of `x = a or b` for an `x` already there
            const auto *sole = SoleUser(merged);
            const bool assigned = sole && sole->operation == LiftedOperation::MOVE && sole->operands[0].value.reg < merged.regIndex;
            if (const auto users = m_currentFunction->users.find(merged); users != m_currentFunction->users.end() && !assigned)
                identifier->bCopiedMerge =
                    std::ranges::any_of(users->second, [](const LiftedInstruction *user) { return user->operation == LiftedOperation::MOVE; });
            identifier->bTemporary = IsTemporary(merged);
            identifier->bCopiedMerge = identifier->bCopiedMerge || (!identifier->bTemporary && (OutlivesRead(merged) || KeptInLocal(merged)));
            nodes.push_back(Fission::MakeShared<VariableDeclarationNode>(identifier));
            declaredInBlock().insert(name);
            m_definedRegisters.insert(reg);
        }
    }
}

bool ASTLifter::IsDuplicableValueArm(uint32_t blockId, uint32_t stopBlockId) const {
    const auto &blocks = m_currentFunction->basicBlocks;
    if (blockId >= blocks.size() || stopBlockId >= blocks.size())
        return false;
    const auto &b = blocks[blockId];
    // only a plain value block whose single successor IS the branch merge; not a header/loop/return, and
    // not a block that flows somewhere else first (duplicating a larger region would be unsound).
    if (b.bType != BlockType::Standard || b.successors.size() != 1 || b.successors[0] != stopBlockId || !b.lpHead || !b.lpTail)
        return false;

    // every real instruction must be a pure, idempotent load/move: re-running it cannot raise, has no
    // side effect, and yields the same value. arithmetic (can raise on bad types), calls, and any
    // table/global/upvalue store are excluded; duplicating those would move or double an effect.
    bool feedsMergePhi = false;
    for (int i = b.lpHead->instructionIndex; i <= b.lpTail->instructionIndex; ++i) {
        const auto &ins = m_currentFunction->lpLiftedFunction->instructions[i];
        if (ins.operation == LiftedOperation::NOP)
            continue;
        if (ins.operation != LiftedOperation::LOAD && ins.operation != LiftedOperation::MOVE)
            return false;
        if (ins.operands.empty() || ins.operands[0].type != LiftedOperandType::Register)
            return false;
        const int32_t dst = ins.operands[0].value.reg;
        for (const auto &phi : blocks[stopBlockId].phiNodes)
            if (!phi.operands.empty() && phi.operands[0].type == LiftedOperandType::Register && phi.operands[0].value.reg == dst)
                feedsMergePhi = true;
    }
    // require the block to actually feed the merge phi; proves it is a value arm, not an empty block.
    return feedsMergePhi;
}

std::optional<std::vector<uint32_t>>
ASTLifter::SharedTailRegion(uint32_t start, uint32_t stop, size_t maxInstructions, size_t maxBlocks, bool singleEntry) const {
    const auto &blocks = m_currentFunction->basicBlocks;
    // with no stop the tail runs to the function's returns
    if (start >= blocks.size() || (stop >= blocks.size() && stop != InvalidBlockId) || start == stop)
        return std::nullopt;
    // forward-only, entered only through `start`, and ending at `stop`, a return, or a `break` out of the innermost loop
    const uint32_t loopExit = m_loopExitStack.empty() ? InvalidBlockId : m_loopExitStack.back();
    std::vector<uint32_t> region;
    boost::unordered_flat_set<uint32_t> inRegion;
    std::vector<uint32_t> pending{start};
    size_t instructions = 0;
    while (!pending.empty()) {
        const uint32_t id = pending.back();
        pending.pop_back();
        if (id >= blocks.size())
            return std::nullopt;
        // The enclosing loop's latch, header or exit bounds a copied tail.
        if (id == stop || id == loopExit || IsInnermostLoopLatch(id) || (id != start && blocks[id].bType == BlockType::LoopHeader))
            continue;
        // a shared `return` is copied wherever it is reached, so it bounds the tail like the stop does
        if (id != start && blocks[id].bType == BlockType::Return && blocks[id].predecessors.size() > 1)
            continue;
        if (!inRegion.insert(id).second)
            continue;
        const auto &block = blocks[id];
        if (inRegion.size() > maxBlocks || !block.lpHead || (block.successors.empty() && block.bType != BlockType::Return) ||
            IsLifting(id))
            return std::nullopt;
        instructions += static_cast<size_t>(block.lpTail - block.lpHead) + 1;
        if (instructions > maxInstructions)
            return std::nullopt;
        for (const uint32_t successor : block.successors) {
            // a loop wholly inside the tail is copied with it, as is a `continue` of the open loop; another back-edge out of the region is not
            if (successor <= id) {
                if (!inRegion.contains(successor) && (m_openLoops.empty() || m_currentFunction->loopTable.loops[m_openLoops.back()].header != successor))
                    return std::nullopt;
                continue;
            }
            pending.push_back(successor);
        }
        region.push_back(id);
    }
    if (!singleEntry)
        return region;
    // a block that rejoins the stop (or leaves the loop) must be entered only through the region; one whose every path ends in a
    // return is copied wherever it is reached, as a shared return is
    const auto boundary = [&](uint32_t id) {
        return id == stop || id == loopExit || IsInnermostLoopLatch(id) || (id < blocks.size() && blocks[id].bType == BlockType::LoopHeader);
    };
    boost::unordered_flat_set<uint32_t> rejoins;
    for (bool grew = true; grew;) {
        grew = false;
        for (const uint32_t id : region)
            if (!rejoins.contains(id) && std::ranges::any_of(blocks[id].successors, [&](uint32_t successor) {
                    return boundary(successor) || rejoins.contains(successor);
                }))
                grew = rejoins.insert(id).second || grew;
    }
    for (const uint32_t id : region)
        if (id != start && rejoins.contains(id))
            for (const uint32_t predecessor : blocks[id].predecessors)
                if (!inRegion.contains(predecessor))
                    return std::nullopt;
    return region;
}

bool ASTLifter::IsDuplicablePureRegion(uint32_t startId, uint32_t stopBlockId) const {
    const auto &blocks = m_currentFunction->basicBlocks;
    if (startId >= blocks.size() || stopBlockId >= blocks.size() || startId == stopBlockId)
        return false;

    // cap region size: real short-circuit value regions are a handful of blocks. a hostile deeply nested
    // boolean DAG must not turn each duplication into unbounded work (the clone budget bounds the count
    // of duplications; this bounds the cost of each).

    // a block is part of a pure short-circuit region iff it only loads/moves values (a value block) or
    // branches on a register's truthiness (JUMPIF/JUMPIFNOT terminator). anything else; a store, call,
    // arithmetic, comparison, global/table op; can raise or have an effect, so it is not duplicable.
    const auto isPureValueOrTruthiness = [&](const BasicBlock &b) -> bool {
        if (!b.lpHead || !b.lpTail)
            return false;
        if (b.bType != BlockType::Standard && b.bType != BlockType::IfHeader)
            return false;
        for (int i = b.lpHead->instructionIndex; i <= b.lpTail->instructionIndex; ++i) {
            const auto &ins = m_currentFunction->lpLiftedFunction->instructions[i];
            switch (ins.operation) {
            case LiftedOperation::NOP:
            case LiftedOperation::LOAD:
            case LiftedOperation::MOVE:
                continue;
            case LiftedOperation::JUMPIF:
            case LiftedOperation::JUMPIFNOT:
                // a truthiness branch on a register is pure, but only valid as the block terminator.
                if (&ins != b.lpTail || ins.operands.empty() || ins.operands[0].type != LiftedOperandType::Register)
                    return false;
                continue;
            default:
                return false;
            }
        }
        return true;
    };

    // forward flood from startId, stopping at stopBlockId (the merge boundary). every block reached must
    // be pure and every successor must stay inside the region or hit stopBlockId; an escape to a
    // non-pure block, a return, or a dangling edge means stopBlockId does not post-dominate the region
    // and re-lifting up to it would pull in something with side effects.
    boost::unordered_flat_set<uint32_t> region;
    std::vector<uint32_t> stack{startId};
    bool feedsMergePhi = false;
    while (!stack.empty()) {
        const uint32_t cur = stack.back();
        stack.pop_back();
        if (cur == stopBlockId)
            continue; // the merge is the boundary; do not traverse into it.
        if (cur >= blocks.size())
            return false;
        if (!region.insert(cur).second)
            continue;
        if (region.size() > kMaxPureRegionBlocks)
            return false;
        const auto &b = blocks[cur];
        if (!isPureValueOrTruthiness(b) || b.successors.empty())
            return false; // impure, or a pure exit that is not the merge (region does not reconverge).
        // a value block that defines a register read by the merge phi proves this is a value-producing
        // short-circuit, not an arbitrary pure region.
        for (int i = b.lpHead->instructionIndex; i <= b.lpTail->instructionIndex; ++i) {
            const auto &ins = m_currentFunction->lpLiftedFunction->instructions[i];
            if ((ins.operation != LiftedOperation::LOAD && ins.operation != LiftedOperation::MOVE) || ins.operands.empty() ||
                ins.operands[0].type != LiftedOperandType::Register)
                continue;
            const int32_t dst = ins.operands[0].value.reg;
            for (const auto &phi : blocks[stopBlockId].phiNodes)
                if (!phi.operands.empty() && phi.operands[0].type == LiftedOperandType::Register && phi.operands[0].value.reg == dst)
                    feedsMergePhi = true;
        }
        for (const uint32_t succ : b.successors) {
            if (succ >= blocks.size())
                return false;
            stack.push_back(succ);
        }
    }
    return feedsMergePhi;
}

bool ASTLifter::IsInnermostLoopLatch(uint32_t blockId) const {
    if (m_openLoops.empty() || m_currentFunction->loopTable.RoleOf(m_openLoops.back(), blockId) != Fission::EdgeRole::Continue)
        return false;
    const auto &loop = m_currentFunction->loopTable.loops[m_openLoops.back()];
    return !loop.joinsAtTest || blockId != loop.continueAt;
}

bool ASTLifter::EndsOpenPass(uint32_t blockId) const {
    return !m_openLoops.empty() && (IsInnermostLoopLatch(blockId) || m_currentFunction->loopTable.loops[m_openLoops.back()].follow == blockId);
}

void ASTLifter::BuildPostDominators() {
    m_postDominatorParent.clear();
    m_postDominatorDepth.clear();
    m_postDominatorsBuilt = true;
    if (!m_currentFunction)
        return;
    const auto &blocks = m_currentFunction->basicBlocks;
    if (blocks.empty())
        return;
    const int32_t virtualExit = static_cast<int32_t>(blocks.size());
    AnalyzedFunction reversed;
    BasicBlock exitBlock;
    exitBlock.dwBlockId = static_cast<uint32_t>(virtualExit);
    reversed.basicBlocks.push_back(exitBlock);
    // derive the reverse edges from the successor lists: `predecessors` need not be populated here
    std::vector<std::vector<uint32_t>> reverseEdges(blocks.size());
    for (size_t i = 0; i < blocks.size(); ++i)
        for (const uint32_t succ : blocks[i].successors)
            if (succ < blocks.size())
                reverseEdges[succ].push_back(blocks[i].dwBlockId);
    for (size_t i = 0; i < blocks.size(); ++i) {
        BasicBlock copy;
        copy.dwBlockId = blocks[i].dwBlockId;
        // dominators of the reversed graph are post-dominators of the original
        copy.successors = reverseEdges[i];
        // the dominator walk reads predecessors to compute semidominators; reversed, those are the
        // original successors
        copy.predecessors = blocks[i].successors;
        if (blocks[i].successors.empty() || blocks[i].bType == BlockType::Return)
            copy.successors.push_back(static_cast<uint32_t>(virtualExit));
        reversed.basicBlocks.push_back(std::move(copy));
    }
    // the virtual exit is the entry the dominator walk starts from
    reversed.basicBlocks.front().successors.clear();
    for (size_t i = 1; i < reversed.basicBlocks.size(); ++i)
        if (std::ranges::find(reversed.basicBlocks[i].successors, static_cast<uint32_t>(virtualExit)) != reversed.basicBlocks[i].successors.end())
            reversed.basicBlocks.front().successors.push_back(reversed.basicBlocks[i].dwBlockId);

    m_postDominatorParent.assign(blocks.size(), -1);
    for (const auto &[id, info] : AnalyzeDenominators(reversed))
        if (id >= 0 && id < virtualExit && info.idom >= 0 && info.idom < virtualExit && info.idom != id)
            m_postDominatorParent[static_cast<size_t>(id)] = info.idom;
    constexpr uint32_t kUnknown = std::numeric_limits<uint32_t>::max();
    m_postDominatorDepth.assign(blocks.size(), kUnknown);
    std::vector<uint32_t> chain;
    for (size_t start = 0; start < blocks.size(); ++start) {
        chain.clear();
        int32_t cursor = static_cast<int32_t>(start);
        while (cursor >= 0 && m_postDominatorDepth[static_cast<size_t>(cursor)] == kUnknown) {
            chain.push_back(static_cast<uint32_t>(cursor));
            m_postDominatorDepth[static_cast<size_t>(cursor)] = kUnknown - 1; // on the current chain
            cursor = m_postDominatorParent[static_cast<size_t>(cursor)];
        }
        // a dominator tree has no cycles; should one appear, the chain is cut into a root there
        const uint32_t above = cursor < 0 ? kUnknown : m_postDominatorDepth[static_cast<size_t>(cursor)];
        if (above == kUnknown - 1)
            m_postDominatorParent[chain.back()] = -1;
        uint32_t depth = above >= kUnknown - 1 ? 0 : above + 1;
        for (auto it = chain.rbegin(); it != chain.rend(); ++it)
            m_postDominatorDepth[*it] = depth++;
    }
}

int32_t ASTLifter::NearestCommonPostDominator(uint32_t branchA, uint32_t branchB) {
    if (!m_currentFunction)
        return -1;
    const auto &blocks = m_currentFunction->basicBlocks;
    if (branchA >= blocks.size() || branchB >= blocks.size())
        return -1;
    if (!m_postDominatorsBuilt)
        BuildPostDominators();
    // B's chain meets A's first at their lowest common ancestor, and the walk continues outward from there
    int32_t a = static_cast<int32_t>(branchA);
    int32_t b = static_cast<int32_t>(branchB);
    while (m_postDominatorDepth[static_cast<size_t>(a)] > m_postDominatorDepth[static_cast<size_t>(b)])
        a = m_postDominatorParent[static_cast<size_t>(a)];
    while (m_postDominatorDepth[static_cast<size_t>(b)] > m_postDominatorDepth[static_cast<size_t>(a)])
        b = m_postDominatorParent[static_cast<size_t>(b)];
    while (a != b) {
        a = m_postDominatorParent[static_cast<size_t>(a)];
        b = m_postDominatorParent[static_cast<size_t>(b)];
        if (a < 0 || b < 0)
            return -1;
    }
    // both arms can reach an early exit or a mark of an open loop without joining there
    const auto &table = m_currentFunction->loopTable;
    const auto boundary = [&](uint32_t id) {
        const auto type = blocks[id].bType;
        return type == BlockType::Continue || type == BlockType::Break || type == BlockType::Return || std::ranges::contains(m_loopExitStack, id) ||
               std::ranges::any_of(m_openLoops, [&](uint32_t loop) {
                   const auto &open = table.loops[loop];
                   return id == open.header || id == open.latch || id == open.continueAt;
               });
    };
    for (; a >= 0; a = m_postDominatorParent[static_cast<size_t>(a)]) {
        const auto id = static_cast<uint32_t>(a);
        if (id != branchA && id != branchB && !boundary(id))
            return a;
    }
    return -1;
}

int32_t ASTLifter::FindMergeBlock(uint32_t branchA, uint32_t branchB, bool loopJumpsExit) {
    if (branchA == branchB)
        return static_cast<int32_t>(branchA);

    const uint32_t loopExit = m_loopExitStack.empty() ? InvalidBlockId : m_loopExitStack.back();
    if (branchB == loopExit)
        std::swap(branchA, branchB);
    const CfContext context{m_openLoops.empty() ? Fission::LoopTable::kNone : m_openLoops.back(), loopExit, m_cfGraphEpoch, loopJumpsExit};
    const auto cacheKey = std::make_tuple(branchA, branchB, context);
    if (const auto it = m_mergeCache.find(cacheKey); it != m_mergeCache.end())
        return it->second;

    const auto &blocks = m_currentFunction->basicBlocks;
    const auto &table = m_currentFunction->loopTable;
    const bool inLoop = !m_openLoops.empty() || loopExit != InvalidBlockId;
    // a conditional jump into the innermost loop's latch is a `continue`, not flow into the merge; with
    // `loopJumpsExit`, so is a lifted `continue` block's unconditional jump
    const auto continuesLoop = [&](const BasicBlock &from, uint32_t to) {
        return (from.bTerminator == BlockTerminator::Conditional || (loopJumpsExit && from.bType == BlockType::Continue)) && IsInnermostLoopLatch(to);
    };
    // the same for one that jumps back to the loop's header itself
    const auto startsNextPass = [&](const BasicBlock &from, uint32_t to) {
        return loopJumpsExit && from.bType == BlockType::Continue && !m_openLoops.empty() && table.loops[m_openLoops.back()].header == to;
    };
    const auto sharedReturn = [&](uint32_t id) {
        if (const auto cached = m_cfSharedReturns.find(id); cached != m_cfSharedReturns.end() && cached->second.first == m_cfGraphEpoch)
            return cached->second.second;
        const auto &block = blocks[id];
        const bool answer = block.bType == BlockType::Return && block.predecessors.size() > 1 && block.lpHead &&
                            std::all_of(block.lpHead, block.lpTail + 1, [](const LiftedInstruction &instruction) {
                                return instruction.operation == LiftedOperation::RETURN || instruction.operation == LiftedOperation::NOP;
                            });
        m_cfSharedReturns.insert_or_assign(id, std::pair<uint32_t, bool>{m_cfGraphEpoch, answer});
        return answer;
    };
    // with `loopJumpsExit`, a statement jump into a shared `return` (an unrolled loop's `break`) lifts as its own `return`
    const auto jumpsToSharedReturn = [&](const BasicBlock &from, uint32_t to) {
        return loopJumpsExit && from.lpTail && from.lpTail->operation == LiftedOperation::JUMP && sharedReturn(to);
    };

    // statement arms jump to a shared exit; value arms fall into their return
    const auto enteredByJump = [&](uint32_t id) {
        const auto &block = blocks[id];
        auto &entered = m_returnEnteredByJump[id];
        if (entered.first != block.predecessors.size() + 1)
            entered = {block.predecessors.size() + 1, std::ranges::any_of(block.predecessors, [&](uint32_t pred) {
                           return blocks[pred].lpTail && blocks[pred].lpTail->operation == LiftedOperation::JUMP;
                       })};
        return entered.second;
    };

    const auto flowsForward = [&](uint32_t from, auto &&add) {
        for (const uint32_t succ : blocks[from].successors)
            if (succ > from)
                add(succ);
    };
    const auto witnessFails = [&](uint32_t m, uint32_t x) {
        if (m == x || x == loopExit)
            return false;
        if (const auto witness = m_cfPostDominatesWitness.find(x);
            witness != m_cfPostDominatesWitness.end() && witness->second.context == context && !witness->second.path.contains(m))
            return true;
        const auto joined = m_cfJoinWitness.find(x);
        return m < blocks.size() && joined != m_cfJoinWitness.end() && joined->second.context == context && !joined->second.path.contains(m) &&
               m_forwardReach.try_emplace(m, m).first->second.Contains(joined->second.end, flowsForward);
    };
    // true iff every forward path from x hits M before an exit (back-edges skipped to stay acyclic). The
    // merge must post-dominate both branches; a non-post-dominator causes exponential shared-tail re-lift.
    const auto postDominates = [&](uint32_t m, uint32_t x) -> bool {
        // a `break` arm leaves the region without flowing into any merge
        if (m == x || x == loopExit)
            return true;
        const uint64_t key = (static_cast<uint64_t>(m) << 32) | x;
        if (const auto cached = m_cfPostDominates.find(key); cached != m_cfPostDominates.end() && cached->second.context == context)
            return cached->second.value;
        const auto finish = [&](bool value) {
            m_cfPostDominates.insert_or_assign(key, CfPostDominates{context, value});
            return value;
        };
        if (witnessFails(m, x))
            return finish(false);
        if (m_cfFloodMarks.size() != blocks.size()) {
            m_cfFloodMarks.assign(blocks.size(), 0);
            m_cfFloodParents.assign(blocks.size(), InvalidBlockId);
            m_cfFloodGeneration = 0;
        }
        if (++m_cfFloodGeneration == 0) {
            std::fill(m_cfFloodMarks.begin(), m_cfFloodMarks.end(), 0);
            m_cfFloodGeneration = 1;
        }
        const uint32_t floodGeneration = m_cfFloodGeneration;
        auto &stack = m_cfFloodStack;
        stack.clear();
        stack.emplace_back(x, InvalidBlockId);
        // the path to `end` avoids m and fails the walk whatever m is
        const auto failWithWitness = [&](uint32_t end) {
            auto &witness = m_cfPostDominatesWitness[x];
            witness.context = context;
            witness.path.clear();
            for (uint32_t id = end; id != InvalidBlockId; id = m_cfFloodParents[id])
                witness.path.insert(id);
            return finish(false);
        };
        bool reached = false;
        bool leftRegion = false;
        ForwardReach *mergeReach = nullptr;
        const bool valueReturn = m < blocks.size() && blocks[m].bType == BlockType::Return && !(sharedReturn(m) && enteredByJump(m));
        const auto mergeReaches = [&](uint32_t target) {
            if (!mergeReach)
                mergeReach = &m_forwardReach.try_emplace(m, m).first->second;
            return mergeReach->Contains(target, flowsForward);
        };
        // the walk below folded bottom-up, shared by every x asked against this m once walks against it have covered the
        // graph's size; walks that fail early stay cheaper, and a failing x still walks for its witness. Repeated
        // targets keep their folded summaries in a small cache instead of rebuilding them every time another target
        // is asked about.
        constexpr uint8_t kMergeFoldPromoteAfter = 4;
        auto useCount = m_cfMergeWalkUses.find(m);
        if (useCount == m_cfMergeWalkUses.end())
            useCount = m_cfMergeWalkUses.emplace(m, 0).first;
        if (useCount->second < kMergeFoldPromoteAfter)
            ++useCount->second;
        const auto current = [&](const CfMergeWalk &walk) {
            return walk.m == m && walk.blocks == blocks.data() && walk.context == context && walk.stamps.size() == blocks.size();
        };
        const bool cachedFold = useCount->second >= kMergeFoldPromoteAfter && x < blocks.size();
        CfMergeWalk *foldSlot = &m_cfMergeWalk;
        if (cachedFold) {
            auto slot = std::ranges::find_if(m_cfMergeWalkCache, current);
            if (slot == m_cfMergeWalkCache.end())
                slot = std::ranges::min_element(m_cfMergeWalkCache, {}, &CfMergeWalk::lastUse);
            foldSlot = &*slot;
        }
        auto &fold = *foldSlot;
        bool folded = x < blocks.size();
        if (!current(fold)) {
            fold.blocks = blocks.data();
            fold.m = m;
            fold.context = context;
            if (fold.stamps.size() != blocks.size()) {
                fold.stamps.assign(blocks.size(), 0);
                fold.summaries.resize(blocks.size());
                fold.generation = 0;
            }
            ++fold.generation;
            fold.walked = 0;
        }
        if (cachedFold)
            fold.lastUse = ++m_cfMergeWalkClock;
        folded = folded && (cachedFold || fold.walked >= blocks.size());
        const auto walked = [&](const BasicBlock &block, uint32_t succ) {
            return succ > block.dwBlockId && succ != m && !continuesLoop(block, succ) && succ != loopExit && !jumpsToSharedReturn(block, succ);
        };
        fold.stack.clear();
        if (folded && fold.stamps[x] != fold.generation)
            fold.stack.emplace_back(x, 0);
        while (folded && !fold.stack.empty()) {
            auto &[id, next] = fold.stack.back();
            const auto &block = blocks[id];
            if (next < block.successors.size()) {
                const uint32_t succ = block.successors[next++];
                if (walked(block, succ)) {
                    if (succ >= blocks.size())
                        folded = false;
                    else if (fold.stamps[succ] != fold.generation)
                        fold.stack.emplace_back(succ, 0);
                }
                continue;
            }
            CfMergeWalk::Summary summary;
            summary.deadEnd = block.successors.empty() && block.bType != BlockType::Return;
            summary.endJoins = block.successors.empty() && !inLoop && m < blocks.size() && (valueReturn || mergeReaches(id));
            for (const uint32_t succ : block.successors) {
                if (startsNextPass(block, succ))
                    summary.leaves = true;
                else if (succ <= id)
                    summary.lowestBack = (std::min)(summary.lowestBack, succ);
                else if (succ == m)
                    summary.reached = true;
                else if (!walked(block, succ))
                    summary.leaves = true;
                else {
                    const auto &below = fold.summaries[succ];
                    summary.lowestBack = (std::min)(summary.lowestBack, below.lowestBack);
                    summary.belowJoins = summary.belowJoins || below.joins;
                    summary.deadEnd = summary.deadEnd || below.deadEnd;
                    summary.endJoins = summary.endJoins || below.endJoins;
                    summary.reached = summary.reached || below.reached;
                    summary.leaves = summary.leaves || below.leaves;
                }
            }
            summary.joins = summary.belowJoins || (m < blocks.size() && block.bType != BlockType::Return && mergeReaches(id));
            fold.summaries[id] = summary;
            fold.stamps[id] = fold.generation;
            fold.stack.pop_back();
        }
        if (folded) {
            const auto &summary = fold.summaries[x];
            if (!summary.belowJoins && summary.lowestBack >= x && !summary.deadEnd && !summary.endJoins &&
                (summary.reached || (loopJumpsExit && summary.leaves)))
                return finish(true);
        }
        while (!stack.empty()) {
            const auto [cur, parent] = stack.back();
            stack.pop_back();
            if (cur == m)
                continue; // this path reached M
            if (m_cfFloodMarks[cur] == floodGeneration)
                continue;
            m_cfFloodMarks[cur] = floodGeneration;
            m_cfFloodParents[cur] = parent;
            ++fold.walked;
            const auto &block = blocks[cur];
            // flow that reaches M's own continuation without passing M joins past it, whatever exit it takes later
            if (cur != x && m < blocks.size() && block.bType != BlockType::Return && mergeReaches(cur)) {
                // the walk could go on from here to the region's end, and any m off that way leading there fails as well
                auto &witness = m_cfJoinWitness[x];
                witness.context = context;
                witness.path.clear();
                for (uint32_t id = cur; id != InvalidBlockId; id = m_cfFloodParents[id])
                    witness.path.insert(id);
                witness.end = cur;
                for (uint32_t at = cur; at != InvalidBlockId;) {
                    const auto &from = blocks[at];
                    uint32_t furthest = InvalidBlockId;
                    for (const uint32_t succ : from.successors)
                        if (succ > at && succ < blocks.size() && blocks[succ].bType != BlockType::Return && !startsNextPass(from, succ) &&
                            !continuesLoop(from, succ) && succ != loopExit && !jumpsToSharedReturn(from, succ) &&
                            (furthest == InvalidBlockId || succ > furthest))
                            furthest = succ;
                    if (furthest != InvalidBlockId) {
                        witness.path.insert(furthest);
                        witness.end = furthest;
                    }
                    at = furthest;
                }
                return finish(false);
            }
            for (const uint32_t succ : block.successors) {
                // block ids follow instruction order, so a backward edge continues a loop (bridges and latches alike)
                if (startsNextPass(block, succ)) {
                    leftRegion = true;
                    continue;
                }
                if (succ <= cur) {
                    if (succ < x)
                        return failWithWitness(cur); // the enclosing loop's next iteration is reached without passing M
                    continue;                 // an inner loop's back-edge: ignore to keep the walk acyclic
                }
                if (succ == m)
                    reached = true;
                else if (continuesLoop(block, succ) || succ == loopExit || jumpsToSharedReturn(block, succ))
                    leftRegion = true; // `continue` and `break` leave the region without flowing into any merge
                else
                    stack.emplace_back(succ, cur);
            }
            // an exit is reachable from x without passing through M; an early `return` leaves the region like `break`.
            // Not when M returns too (arms ending in copies of one `return` are value arms) or M reaches that return (a join).
            if (block.successors.empty() && block.bType != BlockType::Return)
                return failWithWitness(cur);
            if (block.successors.empty() && !inLoop && m < blocks.size() && (valueReturn || mergeReaches(cur)))
                return finish(false);
        }
        // an arm that only leaves the region imposes no merge of its own
        return finish(reached || (loopJumpsExit && leftRegion));
    };

    int32_t result = -1;
    const auto usesTerminalFold = [&](uint32_t id) {
        const auto &block = blocks.at(id);
        if (block.bType != BlockType::Return)
            return false;
        if (enteredByJump(id))
            return false;
        // only a short-circuit value, whose merged register is tested on the way here, is consumed before the bare `return`
        const auto testsMergedValue = [&](const LiftedInstruction &phi) {
            return std::ranges::any_of(block.predecessors, [&](uint32_t pred) {
                const auto *tail = blocks[pred].lpTail;
                return tail && (tail->operation == LiftedOperation::JUMPIF || tail->operation == LiftedOperation::JUMPIFNOT) && !tail->operands.empty() &&
                       tail->operands[0].type == LiftedOperandType::Register && tail->operands[0].value.reg == phi.operands[0].value.reg;
            });
        };
        if (block.lpTail->operands.size() > 1 && block.lpTail->operands[1].value.imm.n == 1 &&
            std::all_of(
                block.lpHead, block.lpTail,
                [](const LiftedInstruction &instruction) {
                    return instruction.operation == LiftedOperation::RETURN || instruction.operation == LiftedOperation::NOP;
                }
            ) &&
            std::ranges::any_of(block.phiNodes, testsMergedValue))
            return true;
        return std::all_of(block.lpHead, block.lpTail + 1, [](const LiftedInstruction &instruction) {
            return instruction.operation == LiftedOperation::RETURN || instruction.operation == LiftedOperation::NOP;
        });
    };
    if (!usesTerminalFold(branchA) && !usesTerminalFold(branchB)) {
        // the walk skips `break` edges, so the loop exit would trivially post-dominate a body that falls into it;
        // a `continue` edge likewise reaches the latch before the code the other paths merge into
        const auto follows = [&](const BasicBlock &block, uint32_t cur, uint32_t succ) {
            return succ > cur && (succ != loopExit || succ == branchA) && (!continuesLoop(block, succ) || succ == branchA || succ == branchB);
        };
        // Fast -1 without the downstream search (which otherwise runs once per loop over the rest
        // of the function, quadratic on sequential loops). Sound only under all of these: the
        // query is not a loop-jumps-exit retry (whose second search can join at the latch), arm A
        // reaches its own latch through follows-edges strictly inside its loop, and both A and its
        // latch sit below the other arm B. Then every candidate the search could test lies past B
        // while the witness path lies below it, so postDominates walks the witness to the latch
        // back-edge and fails it: no merge exists.
        if (!loopJumpsExit) {
            const auto reachesOwnLatch = [&](uint32_t arm, uint32_t other) {
                if (arm >= other || arm >= blocks.size() || arm == loopExit)
                    return false;
                constexpr uint32_t kNoLoop = Fission::LoopTable::kNone;
                for (uint32_t index = table.LoopOf(arm); index != kNoLoop; index = table.loops[index].parent.value_or(kNoLoop)) {
                    const auto &loop = table.loops[index];
                    if (loop.header >= arm || loop.header > loop.latch || loop.latch >= other || loop.latch >= blocks.size() ||
                        !std::ranges::contains(blocks[loop.latch].successors, loop.header))
                        continue;
                    std::vector<uint32_t> pending{loop.latch};
                    boost::unordered_flat_set<uint32_t> seen{loop.latch};
                    while (!pending.empty()) {
                        const uint32_t cur = pending.back();
                        pending.pop_back();
                        if (cur == arm)
                            return true;
                        for (const uint32_t prev : blocks[cur].predecessors)
                            // the merge walk traverses only follows-edges, so the witness must use them too
                            if (prev != loop.header && prev < blocks.size() && table.Contains(index, prev) && follows(blocks[prev], prev, cur) &&
                                seen.insert(prev).second)
                                pending.push_back(prev);
                    }
                }
                return false;
            };
            if (reachesOwnLatch(branchA, branchB) || reachesOwnLatch(branchB, branchA)) {
                m_mergeCache.emplace(cacheKey, -1);
                return -1;
            }
        }
        if (!loopJumpsExit && blocks[branchA].successors.size() == 1 && blocks[branchA].successors.front() == branchB &&
            follows(blocks[branchA], branchA, branchB)) {
            const auto merge = static_cast<int32_t>(branchB);
            m_mergeCache.emplace(cacheKey, merge);
            return merge;
        }
        if (!loopJumpsExit && branchA != loopExit && blocks[branchB].successors.size() == 1 && blocks[branchB].successors.front() == branchA &&
            follows(blocks[branchB], branchB, branchA)) {
            const auto merge = static_cast<int32_t>(branchA);
            m_mergeCache.emplace(cacheKey, merge);
            return merge;
        }
        // Both arms flow straight to one shared block through single-successor follows-edges:
        // the ordered search below tests that block first and both post-dominance walks succeed
        // trivially, so answer without flooding the rest of the function (quadratic on long
        // if-chains). The merge is the first block of branchB's chain that also lies on
        // branchA's chain. This is sound because follows-edges strictly increase block ids:
        // everything the search could test before the merge sits below it, while anything the
        // mapped prefix omits (forks past the walk's stop, if any) sits above it, so the two
        // sets cannot overlap and the merge verifies exactly as the search would. Either arm
        // shared would itself win or tie there, which only the full search below can decide,
        // so those fall back. Plain queries only (the retry may join at a shared exit instead),
        // and neither arm may be the loop exit (which takes a different path through the search).
        if (!loopJumpsExit && branchA != loopExit && branchB != loopExit) {
            // Collects single-successor follows-edges from arm into the set; stops at any fork,
            // barrier, or cap, leaving longer chains to the full search below.
            constexpr size_t kMaxChainHops = 64;
            boost::unordered_flat_set<uint32_t> chainA{branchA};
            for (uint32_t cur = branchA, hops = 0; hops < kMaxChainHops; ++hops) {
                if (cur >= blocks.size() || blocks[cur].successors.size() != 1)
                    break;
                const uint32_t next = blocks[cur].successors.front();
                if (next >= blocks.size() || !follows(blocks[cur], cur, next) || next == cur)
                    break;
                cur = next;
                chainA.insert(cur);
            }
            // Descends branchB's chain in order; the first block shared with A is the merge the
            // ordered search tests (and verifies) first. Either arm shared would itself win or
            // tie there, which only the full search below can decide, so those fall back.
            uint32_t found = InvalidBlockId;
            for (uint32_t cur = branchB, hops = 0; hops <= kMaxChainHops; ++hops) {
                if (cur >= blocks.size())
                    break;
                if (chainA.contains(cur)) {
                    if (cur == branchA || cur == branchB)
                        break;
                    found = cur;
                    break;
                }
                if (blocks[cur].successors.size() != 1)
                    break;
                const uint32_t next = blocks[cur].successors.front();
                if (next >= blocks.size() || !follows(blocks[cur], cur, next) || next == cur)
                    break;
                cur = next;
            }
            if (found != InvalidBlockId) {
                m_mergeCache.emplace(cacheKey, static_cast<int32_t>(found));
                return static_cast<int32_t>(found);
            }
        }
        // a block post-dominating branchA is reached from it; the rest need no walk
        ForwardReach fromA(branchA);
        if (branchA == loopExit)
            fromA.frontier = {};
        const auto reachedFromA = [&](uint32_t id) {
            return fromA.Contains(id, [&](uint32_t from, auto &&add) {
                for (const uint32_t succ : blocks[from].successors)
                    if (follows(blocks[from], from, succ))
                        add(succ);
            });
        };
        // a loop is entered through its header alone, so a block further in is no join of arms that both come to the loop from outside
        const auto insideOtherLoop = [&](uint32_t id) {
            constexpr uint32_t kNoLoop = Fission::LoopTable::kNone;
            for (uint32_t loop = table.LoopOf(id); loop != kNoLoop; loop = table.loops[loop].parent.value_or(kNoLoop)) {
                if (std::ranges::contains(m_openLoops, loop))
                    return false;
                const uint32_t header = table.loops[loop].header;
                const auto comesFromInside = [&](uint32_t arm) { return arm != header && table.Contains(loop, arm); };
                if (id != header && !comesFromInside(branchA) && !comesFromInside(branchB))
                    return true;
            }
            return false;
        };
        // nor is what a loop in an arm runs into without a way on from there: it is lifted inside that loop
        const auto endsOtherLoop = [&](uint32_t id) {
            EnsureDominatorIntervals();
            const uint32_t first = (std::min)(branchA, branchB);
            for (auto above = m_dominators->find(static_cast<int32_t>(id)); above != m_dominators->end();) {
                const int32_t at = above->second.idom;
                if (at < static_cast<int32_t>(first) || at == above->first)
                    return false;
                const uint32_t loop = LoopToOpen(static_cast<uint32_t>(at));
                if (loop != Fission::LoopTable::kNone) {
                    const auto &follow = table.loops[loop].follow;
                    if (!follow || (*follow != id && !m_forwardReach.try_emplace(*follow, *follow).first->second.Contains(id, flowsForward)))
                        return true;
                }
                above = m_dominators->find(at);
            }
            return false;
        };
        // nearest block (BFS from branchB) that post-dominates both branches is the immediate merge.
        boost::unordered_flat_set<uint32_t> visited;
        std::queue<uint32_t> q;
        q.push(branchB);
        visited.insert(branchB);
        // the walk below climbs from branchB, so it never meets a reach from A that dies out under branchB
        if (!loopJumpsExit && branchA != loopExit && branchA < branchB) {
            reachedFromA(branchB - 1);
            if (fromA.frontier.empty())
                q.pop();
        }
        while (!q.empty()) {
            const uint32_t cur = q.front();
            q.pop();
            // the retry looks for a join before the region's shared exit, not the exit itself
            const bool sharedExit = loopJumpsExit && sharedReturn(cur);
            if (!sharedExit && (branchA == loopExit || reachedFromA(cur)) && !insideOtherLoop(cur) && !witnessFails(cur, branchB) &&
                postDominates(cur, branchA) && postDominates(cur, branchB) && !endsOtherLoop(cur)) {
                result = static_cast<int32_t>(cur);
                break;
            }
            const auto &block = blocks[cur];
            for (const uint32_t succ : block.successors)
                if (follows(block, cur, succ) && visited.insert(succ).second)
                    q.push(succ);
        }
        // one arm may only leave the region; then the join is where the other arm's flow continues
        // postDominates(InvalidBlockId, x), whose walk has no merge to stop at, folded bottom-up once per block
        const auto regionExits = [&](uint32_t x) -> const CfRegionExits & {
            const auto current = [&](uint32_t id) {
                const auto found = m_cfRegionExits.find(id);
                return found != m_cfRegionExits.end() && found->second.context == context;
            };
            const auto walked = [&](const BasicBlock &block, uint32_t succ) {
                return succ > block.dwBlockId && !continuesLoop(block, succ) && succ != loopExit && !jumpsToSharedReturn(block, succ);
            };
            std::vector<std::pair<uint32_t, size_t>> stack;
            if (!current(x))
                stack.emplace_back(x, 0);
            while (!stack.empty()) {
                auto &[id, next] = stack.back();
                const auto &block = blocks[id];
                if (next < block.successors.size()) {
                    const uint32_t succ = block.successors[next++];
                    if (walked(block, succ) && !current(succ))
                        stack.emplace_back(succ, 0);
                    continue;
                }
                CfRegionExits exits{context, std::numeric_limits<uint32_t>::max(), false, false};
                exits.deadEnd = block.successors.empty() && block.bType != BlockType::Return;
                for (const uint32_t succ : block.successors) {
                    if (succ <= id)
                        exits.lowestBack = (std::min)(exits.lowestBack, succ);
                    else if (!walked(block, succ))
                        exits.leaves = true;
                    else {
                        const auto &below = m_cfRegionExits.at(succ);
                        exits.lowestBack = (std::min)(exits.lowestBack, below.lowestBack);
                        exits.deadEnd = exits.deadEnd || below.deadEnd;
                        exits.leaves = exits.leaves || below.leaves;
                    }
                }
                m_cfRegionExits.insert_or_assign(id, exits);
                stack.pop_back();
            }
            return m_cfRegionExits.at(x);
        };
        const auto onlyLeavesRegion = [&](uint32_t x) {
            if (x == loopExit)
                return true;
            const auto &exits = regionExits(x);
            return exits.lowestBack >= x && !exits.deadEnd && loopJumpsExit && exits.leaves;
        };
        if (const bool leavesA = result < 0 && loopJumpsExit && onlyLeavesRegion(branchA); result < 0 && loopJumpsExit && leavesA != onlyLeavesRegion(branchB)) {
            // the arm that stays in the region rejects most candidates, and its failed walks leave witnesses that reject the rest
            const uint32_t staying = leavesA ? branchB : branchA, leaving = leavesA ? branchA : branchB;
            // ascending over everything either arm reaches; the forward reach from A grows in id order as it is asked
            // the fallthrough arm is the `then` body, never the join
            for (uint32_t cur = (std::min)(branchA, branchB); cur < blocks.size(); ++cur)
                if ((visited.contains(cur) || reachedFromA(cur)) && cur != branchB && !insideOtherLoop(cur) && !witnessFails(cur, branchB) &&
                    postDominates(cur, staying) && postDominates(cur, leaving) && !endsOtherLoop(cur)) {
                    result = static_cast<int32_t>(cur);
                    break;
                }
        }
    }

    m_mergeCache.emplace(cacheKey, result);
    return result;
}

uint32_t ASTLifter::JoinOfArms(uint32_t testId, uint32_t trueIdx, uint32_t falseIdx, uint32_t stopBlockId, bool compoundTest) {
    const auto &blocks = m_currentFunction->basicBlocks;
    const auto &table = m_currentFunction->loopTable;
    if (testId >= blocks.size() || trueIdx >= blocks.size() || falseIdx >= blocks.size())
        return InvalidBlockId;
    const bool inLoop = !m_openLoops.empty() || !m_loopExitStack.empty();
    const uint32_t loopExit = m_loopExitStack.empty() ? InvalidBlockId : m_loopExitStack.back();
    const auto otherArm = [&](uint32_t arm) { return arm == trueIdx ? falseIdx : trueIdx; };
    const auto isArm = [&](uint32_t id) { return id == trueIdx || id == falseIdx; };
    const auto reaches = [&](uint32_t from, uint32_t to) { return CanReach(from, to, testId, {testId}); };
    const auto returnOnly = [&](uint32_t id) {
        const auto &block = blocks[id];
        return block.bType == BlockType::Return && std::all_of(block.lpHead, block.lpTail + 1, [](const LiftedInstruction &instruction) {
                   return instruction.operation == LiftedOperation::RETURN || instruction.operation == LiftedOperation::NOP;
               });
    };
    const auto leavesPass = [&](uint32_t id) { return id == loopExit || IsInnermostLoopLatch(id); };
    // an unconditional jump typed `continue` or `break` is one only while a loop is open
    const auto earlyExit = [&](uint32_t id) {
        return leavesPass(id) || (inLoop && (blocks[id].bType == BlockType::Continue || blocks[id].bType == BlockType::Break));
    };
    // Marks what runs from `from` in this pass of the open loop without entering `around`, and tells whether that comes to `around`.
    const auto flood = [&](uint32_t from, uint32_t around, BlockMarks &seen, std::vector<uint32_t> &ran) {
        seen.Clear(blocks.size());
        ran.clear();
        bool met = false;
        std::vector<uint32_t> pending{from};
        while (!pending.empty()) {
            const uint32_t id = pending.back();
            pending.pop_back();
            met = met || id == around;
            if (id >= blocks.size() || id == around || id == testId || leavesPass(id) ||
                std::ranges::any_of(m_openLoops, [&](uint32_t loop) { return table.loops[loop].header == id; }) || !seen.Insert(id))
                continue;
            ran.push_back(id);
            pending.insert(pending.end(), blocks[id].successors.begin(), blocks[id].successors.end());
        }
        return met;
    };
    std::vector<uint32_t> around, after;
    const auto runsInto = [&](uint32_t from, uint32_t to) { return flood(from, to, m_cfAround, around); };
    struct Passage {
        bool comes; // the arm gets to the join
        bool past;  // it also gets around it, to the region's end or to code the join goes on to
    };
    const auto passage = [&](uint32_t arm, uint32_t join) {
        const bool comes = runsInto(arm, join);
        bool past = stopBlockId != join && m_cfAround.Contains(stopBlockId);
        // code nothing else enters is the arm's own
        const auto entered = [&](uint32_t id) {
            return !returnOnly(id) &&
                   std::ranges::any_of(blocks[id].predecessors, [&](uint32_t pred) { return pred != testId && !m_cfAround.Contains(pred); });
        };
        if (!past && std::ranges::any_of(around, entered)) {
            flood(join, InvalidBlockId, m_cfAfter, after);
            past = std::ranges::any_of(around, [&](uint32_t id) { return m_cfAfter.Contains(id) && !returnOnly(id); });
        }
        return Passage{comes, past};
    };

    auto merge = static_cast<uint32_t>(FindMergeBlock(trueIdx, falseIdx));

    // an arm's lifted `continue`, or an unrolled loop's `break` into the shared `return`, only skips the code the arms meet at
    bool skipsLoopJumps = false;
    const auto enteredByJump = [&](uint32_t id) {
        return std::ranges::any_of(blocks[id].predecessors, [&](uint32_t pred) {
            const auto *tail = blocks[pred].lpTail;
            return tail && tail->operation == LiftedOperation::JUMP;
        });
    };
    const bool noJoinYet = merge == InvalidBlockId || IsInnermostLoopLatch(merge);
    if (noJoinYet || (returnOnly(merge) && enteredByJump(merge))) {
        const auto join = static_cast<uint32_t>(FindMergeBlock(trueIdx, falseIdx, true));
        // an arm with code before its jump to the latch joins there as `if`/`else`; only a bare jump is `continue`
        const auto joinsAtLatch = [&](uint32_t arm) {
            const auto &block = blocks[arm];
            return merge != InvalidBlockId && arm != join && block.lpHead &&
                   std::any_of(
                       block.lpHead, block.lpTail + 1,
                       [](const LiftedInstruction &instruction) {
                           return instruction.operation != LiftedOperation::NOP && instruction.operation != LiftedOperation::JUMP;
                       }
                   ) &&
                   !reaches(arm, join);
        };
        const auto staysBefore = [&] {
            return stopBlockId == InvalidBlockId || join == stopBlockId || reaches(join, stopBlockId) ||
                   // no arm gets to the region's end, so none is cut short by a join that leaves too
                   (!reaches(trueIdx, stopBlockId) && !reaches(falseIdx, stopBlockId));
        };
        // a join one arm alone comes to closes that arm ahead of code that may still read its locals
        const auto strandsLocals = [&] {
            const bool fromTrue = reaches(trueIdx, join);
            if (isArm(join) || fromTrue == reaches(falseIdx, join))
                return false;
            runsInto(fromTrue ? trueIdx : falseIdx, join);
            for (const uint32_t id : around)
                for (const auto *inst = blocks[id].lpHead; inst && inst <= blocks[id].lpTail; ++inst)
                    if (const auto defs = m_defsByInstruction.find(inst); defs != m_defsByInstruction.end())
                        for (const auto &value : defs->second)
                            if (const auto users = m_currentFunction->users.find(value); users != m_currentFunction->users.end())
                                for (const auto *user : users->second)
                                    if (user->operation != LiftedOperation::PHI && BlockDominates(static_cast<int32_t>(join), DefinitionBlock(user)))
                                        return true;
            return false;
        };
        if (join != InvalidBlockId && !IsInnermostLoopLatch(join) && staysBefore() && !strandsLocals() &&
            // an `elseif` chain's arms jump to their shared return too; its only other join sits inside one arm
            (noJoinYet ? !joinsAtLatch(trueIdx) && !joinsAtLatch(falseIdx) : !isArm(join) && reaches(trueIdx, join) && reaches(falseIdx, join))) {
            merge = join;
            skipsLoopJumps = true;
        }
    }
    // a join past the region's end means one arm leaves early; the other one joins at that end
    const bool stopIsArm = stopBlockId != InvalidBlockId && isArm(stopBlockId);
    bool guards = false;
    if (stopBlockId != InvalidBlockId && !stopIsArm && merge != stopBlockId && (merge == InvalidBlockId || reaches(stopBlockId, merge)) &&
        reaches(trueIdx, stopBlockId) != reaches(falseIdx, stopBlockId)) {
        const uint32_t leaver = reaches(trueIdx, stopBlockId) ? falseIdx : trueIdx;
        // the other arm runs into the one that leaves too, and gets to the latch by a `continue`
        const bool shared = IsInnermostLoopLatch(stopBlockId) && !leavesPass(leaver) && !returnOnly(leaver) && reaches(otherArm(leaver), leaver);
        // whether the region's end reads what the other arm writes to a register an older local held
        const auto readsLocals = [&] {
            runsInto(otherArm(leaver), stopBlockId);
            for (const uint32_t id : around)
                for (const auto *inst = blocks[id].lpHead; inst && inst <= blocks[id].lpTail; ++inst)
                    if (const auto defs = m_defsByInstruction.find(inst); defs != m_defsByInstruction.end())
                        for (const auto &value : defs->second)
                            if (const auto users = m_currentFunction->users.find(value);
                                users != m_currentFunction->users.end() && m_definedRegisters.contains(value.regIndex))
                                for (const auto *user : users->second)
                                    if (user->operation != LiftedOperation::PHI && BlockDominates(static_cast<int32_t>(stopBlockId), DefinitionBlock(user)))
                                        return true;
            return false;
        };
        // then the leaver, laid out first, guards the other arm
        guards = !shared && leaver < otherArm(leaver) && !leavesPass(leaver) && !runsInto(leaver, otherArm(leaver)) && readsLocals();
        merge = shared ? leaver : guards ? otherArm(leaver) : stopBlockId;
    }
    const bool fromGraph = merge != InvalidBlockId;

    // An arm that is the region's end is empty, so the join is that end, unless it only computes values and falls into the other arm.
    const auto stopFallsIntoMerge = [&] {
        const auto &stop = blocks[stopBlockId];
        return merge != stopBlockId && isArm(merge) && stop.bType == BlockType::Standard && stop.successors.size() == 1 && stop.successors.front() == merge &&
               stop.lpHead && stop.lpHead <= stop.lpTail && std::none_of(stop.lpHead, stop.lpTail + 1, [&](const LiftedInstruction &instruction) {
                   return instruction.operation == LiftedOperation::CALL || instruction.operation == LiftedOperation::CALLFB ||
                          instruction.operation == LiftedOperation::RETURN || CanOperationRaise(instruction.operation) || StaysAsStatement(&instruction);
               });
    };
    if (stopIsArm && !returnOnly(stopBlockId) && !stopFallsIntoMerge()) {
        // a jump to the loop's own latch reads as the guard `if c then continue end`, the other arm after it
        const uint32_t other = otherArm(stopBlockId);
        merge = IsInnermostLoopLatch(stopBlockId) && other != stopBlockId && !leavesPass(other) ? other : stopBlockId;
    }
    // a returned value's merge is this test's join when the other arm computes into its phi
    if (stopIsArm && returnOnly(stopBlockId) && !blocks[stopBlockId].phiNodes.empty() && reaches(otherArm(stopBlockId), stopBlockId))
        merge = stopBlockId;

    // whether every path from `start` climbs to `end` or returns, and both happen
    const auto endsAtOrReturns = [&](uint32_t start, uint32_t end) {
        if (end < start)
            return false;
        boost::unordered_flat_set<uint32_t> seen;
        std::vector<uint32_t> pending{start};
        bool ends = false, returns = false;
        while (!pending.empty()) {
            const uint32_t id = pending.back();
            pending.pop_back();
            if (id == end)
                ends = true;
            else if (id == loopExit)
                returns = true;
            else if (id >= blocks.size())
                return false;
            else if (seen.insert(id).second) {
                const auto &block = blocks[id];
                if (block.successors.empty()) {
                    if (block.bType != BlockType::Return || block.bTerminator != BlockTerminator::Return)
                        return false;
                    returns = true;
                }
                for (const uint32_t successor : block.successors) {
                    if (successor <= id)
                        return false;
                    pending.push_back(successor);
                }
            }
        }
        return ends && returns;
    };
    if (merge == InvalidBlockId) {
        const auto terminalReturn = [&](uint32_t id) {
            const auto &block = blocks[id];
            return block.bType == BlockType::Return && block.bTerminator == BlockTerminator::Return && block.successors.empty();
        };
        // whether every path from `start` returns in code laid out before `end`
        const auto returnsBefore = [&](uint32_t start, uint32_t end, bool innerLoops) {
            if (end <= start)
                return false;
            boost::unordered_flat_set<uint32_t> seen;
            std::vector<uint32_t> pending{start};
            while (!pending.empty()) {
                const uint32_t id = pending.back();
                pending.pop_back();
                if (id >= end)
                    return false;
                if (!seen.insert(id).second || blocks[id].bType == BlockType::Return)
                    continue;
                if (blocks[id].successors.empty())
                    return false;
                for (const uint32_t successor : blocks[id].successors) {
                    // a loop inside the arm jumps back to a block of the arm itself
                    if ((successor <= id && (!innerLoops || successor < start)) || successor >= end)
                        return false;
                    pending.push_back(successor);
                }
            }
            return true;
        };
        const bool trueReturns = terminalReturn(trueIdx), falseReturns = terminalReturn(falseIdx);
        // a guard is laid out before what it guards; a returning arm behind another that returns closes an `if`/`else`
        const auto besideReturn = [&](uint32_t returning, uint32_t other) {
            if (CanReach(other, returning, stopBlockId, {testId}))
                return returning;
            return returnsBefore(other, returning, true) ? InvalidBlockId : other;
        };
        if (endsAtOrReturns(trueIdx, falseIdx))
            merge = falseIdx;
        else if (endsAtOrReturns(falseIdx, trueIdx))
            merge = trueIdx;
        else if (trueReturns != falseReturns)
            merge = trueReturns ? besideReturn(trueIdx, falseIdx) : besideReturn(falseIdx, trueIdx);
        else if (trueReturns) {
            // both arms end in a bare `return`, so `if`/`else` and a guard compile alike; a compound test reads as a guard
            const auto bareReturn = [&](uint32_t id) {
                const auto *tail = blocks[id].lpTail;
                return tail->operands.size() > 1 && tail->operands[1].value.imm.n == 1;
            };
            if (compoundTest && bareReturn(trueIdx) && bareReturn(falseIdx))
                merge = falseIdx;
        } else if (returnsBefore(trueIdx, falseIdx, false))
            merge = falseIdx;
        else if (returnsBefore(falseIdx, trueIdx, false))
            merge = trueIdx;
    }

    // a loop's exit is where a `break` goes, never a join
    const bool atOpenExit = merge != InvalidBlockId && merge == loopExit;
    const bool atOuterExit = merge != InvalidBlockId && !atOpenExit && std::ranges::contains(m_loopExitStack, merge);
    if (atOpenExit) {
        if (isArm(merge))
            merge = otherArm(merge);
        else if (endsAtOrReturns(trueIdx, falseIdx))
            merge = falseIdx;
        else if (endsAtOrReturns(falseIdx, trueIdx))
            merge = trueIdx;
        else
            merge = InvalidBlockId;
    }
    // nor is an arm the other one reaches only through this test on a later pass
    const bool onLaterPass = !skipsLoopJumps && !guards && !atOpenExit && fromGraph && isArm(merge) && merge != stopBlockId && otherArm(merge) != loopExit &&
                             !reaches(otherArm(merge), merge);
    if (atOuterExit || onLaterPass)
        merge = InvalidBlockId;
    // one arm flows to the region's end while the other jumps into the latch: join at that end and let the latch edge be a `continue`
    const uint32_t latchArm = IsInnermostLoopLatch(trueIdx) ? trueIdx : falseIdx;
    if (merge != stopBlockId && stopBlockId != InvalidBlockId && (merge == InvalidBlockId || IsInnermostLoopLatch(merge)) && IsInnermostLoopLatch(latchArm) &&
        (otherArm(latchArm) == stopBlockId || CanReach(otherArm(latchArm), stopBlockId, latchArm, {testId})))
        merge = stopBlockId;
    // an open loop's latch is passed every iteration; only a `repeat` has its test there for the body to join at
    if (merge != stopBlockId && std::ranges::any_of(m_openLoops, [&](uint32_t loop) {
            const auto &open = table.loops[loop];
            return open.kind != Fission::LoopInfo::Kind::Repeat && open.latch == merge;
        }))
        merge = InvalidBlockId;
    // an arm that comes to the region's end around the join makes that end the join: lifted up to the join, it would run past the end
    if (merge != InvalidBlockId && stopBlockId < blocks.size() && merge != stopBlockId && !leavesPass(stopBlockId) && (isArm(merge) || !returnOnly(stopBlockId)))
        for (const uint32_t arm : {trueIdx, falseIdx})
            if (arm != merge && arm != stopBlockId && !earlyExit(arm)) {
                runsInto(arm, merge);
                if (m_cfAround.Contains(stopBlockId)) {
                    merge = stopBlockId;
                    break;
                }
            }

    // one arm may come to the other whatever the layout: `if a then b end; c`
    if (merge == InvalidBlockId && !earlyExit(trueIdx) && !earlyExit(falseIdx)) {
        if (const auto way = passage(trueIdx, falseIdx); way.comes && !way.past)
            merge = falseIdx;
        else if (const auto back = passage(falseIdx, trueIdx); back.comes && !back.past)
            merge = trueIdx;
    }
    // an arm computing the value it tests is an operand of `and`/`or`, whose way around the join goes past it; one that acts first is a statement
    if (isArm(merge) && merge != stopBlockId && trueIdx != falseIdx && !earlyExit(otherArm(merge))) {
        const uint32_t armId = otherArm(merge);
        const auto &arm = blocks[armId];
        const auto *tail = arm.lpTail;
        if (tail && arm.lpHead && (tail->operation == LiftedOperation::JUMPIF || tail->operation == LiftedOperation::JUMPIFNOT) && !tail->operands.empty() &&
            tail->operands[0].type == LiftedOperandType::Register) {
            const auto *tested = m_currentFunction->GetDefinition(tail->operands[0]);
            const auto acts = [](const LiftedInstruction &instruction) {
                switch (instruction.operation) {
                case LiftedOperation::CALL:
                case LiftedOperation::CALLFB:
                case LiftedOperation::NAMECALL:
                case LiftedOperation::NAMECALLUDATA:
                case LiftedOperation::SETTABLE:
                case LiftedOperation::SETTABLEKS:
                case LiftedOperation::SETTABLEN:
                case LiftedOperation::SETGLOBAL:
                case LiftedOperation::SETUPVAL:
                    return true;
                default:
                    return false;
                }
            };
            if (tested && BlockOf(tested) == static_cast<int32_t>(armId) && std::none_of(arm.lpHead, arm.lpTail, acts) && passage(armId, merge).past)
                merge = InvalidBlockId;
        }
    }
    // where every path from both arms meets, however the blocks are laid out
    if (merge == InvalidBlockId && !earlyExit(trueIdx) && !earlyExit(falseIdx)) {
        const auto join = static_cast<uint32_t>(NearestCommonPostDominator(trueIdx, falseIdx));
        if (join != InvalidBlockId && !isArm(join) && runsInto(trueIdx, join) && runsInto(falseIdx, join) &&
            (stopBlockId == InvalidBlockId || join == stopBlockId || runsInto(join, stopBlockId)))
            merge = join;
    }
    // where the paths that do not return early meet: what both arms run has one way in
    if (merge == InvalidBlockId && !earlyExit(trueIdx) && !earlyExit(falseIdx)) {
        const bool trueEnds = flood(trueIdx, stopBlockId, m_cfAround, around);
        const bool falseEnds = flood(falseIdx, stopBlockId, m_cfAfter, after);
        const auto shared = [&](uint32_t id) { return m_cfAround.Contains(id) && m_cfAfter.Contains(id); };
        bool several = false;
        for (const uint32_t id : around)
            if (shared(id) && !returnOnly(id) && std::ranges::any_of(blocks[id].predecessors, [&](uint32_t pred) {
                    return pred != testId && !shared(pred) && (m_cfAround.Contains(pred) || m_cfAfter.Contains(pred));
                })) {
                several = merge != InvalidBlockId;
                merge = id;
                if (several)
                    break;
            }
        if (several || isArm(merge) || (merge != InvalidBlockId && stopBlockId != InvalidBlockId && !runsInto(merge, stopBlockId)))
            merge = InvalidBlockId;
        else if (merge == InvalidBlockId && trueEnds && falseEnds)
            merge = stopBlockId;
    }

    // only a direct comparison reads as the guard `if c then continue end`; a short-circuit test would have to be negated for it
    if (isArm(merge) && IsInnermostLoopLatch(merge)) {
        const uint32_t other = otherArm(merge);
        const auto *tail = blocks[testId].lpTail;
        const bool comparison = tail && (tail->operation == LiftedOperation::JUMPXEQK || tail->operation == LiftedOperation::JUMPIFEQ ||
                                         tail->operation == LiftedOperation::JUMPIFNOTEQ || tail->operation == LiftedOperation::JUMPIFLE ||
                                         tail->operation == LiftedOperation::JUMPIFNOTLE || tail->operation == LiftedOperation::JUMPIFLT ||
                                         tail->operation == LiftedOperation::JUMPIFNOTLT);
        if (comparison && other != merge && !earlyExit(other))
            merge = other;
    }
    return merge;
}

bool ASTLifter::UsedOnlyAsTruthiness(const SSARef &value) const {
    std::vector<SSARef> pending{value};
    boost::unordered_flat_set<SSARef, std::hash<SSARef>> seen{value};
    while (!pending.empty()) {
        const SSARef ref = pending.back();
        pending.pop_back();
        if (m_referenceCapturedValues.contains(ref) || m_capturedVariableWrites.contains(ref))
            return false;
        const auto users = m_currentFunction->users.find(ref);
        if (users == m_currentFunction->users.end())
            continue;
        for (const auto *user : users->second)
            switch (user->operation) {
            case LiftedOperation::JUMPIF:
            case LiftedOperation::JUMPIFNOT:
            case LiftedOperation::NOT:
                break;
            case LiftedOperation::PHI:
            case LiftedOperation::MOVE:
                if (const SSARef copy{static_cast<uint8_t>(user->operands[0].value.reg), user->operands[0].ssaVersion}; seen.insert(copy).second)
                    pending.push_back(copy);
                break;
            default:
                return false;
            }
    }
    return true;
}

bool ASTLifter::ConfinedToRegion(const std::set<uint32_t> &region, uint32_t entryId) {
    const auto &blocks = m_currentFunction->basicBlocks;
    const auto readInside = [&](const SSARef &value) {
        if (m_referenceCapturedValues.contains(value) || m_capturedVariableWrites.contains(value))
            return false;
        const auto users = m_currentFunction->users.find(value);
        return users == m_currentFunction->users.end() || std::ranges::all_of(users->second, [&](const LiftedInstruction *user) {
                   if (user->operation == LiftedOperation::PHI && !m_livePhis.contains(user))
                       return true;
                   const int32_t at = DefinitionBlock(user);
                   return at >= 0 && static_cast<uint32_t>(at) != entryId && region.contains(static_cast<uint32_t>(at));
               });
    };
    const auto valueOf = [](const LiftedOperand &operand) { return SSARef{static_cast<uint8_t>(operand.value.reg), operand.ssaVersion}; };
    for (const uint32_t id : region) {
        if (id == entryId)
            continue;
        if (id >= blocks.size())
            return false;
        const auto &block = blocks[id];
        for (const auto &phi : block.phiNodes)
            if (m_livePhis.contains(&phi) && !readInside(valueOf(phi.operands[0])))
                return false;
        for (const LiftedInstruction *inst = block.lpHead; inst && inst <= block.lpTail; ++inst) {
            if (inst->operation == LiftedOperation::NOP || inst->operation == LiftedOperation::PHI || IsFastCall(inst->operation) ||
                (inst == block.lpTail && (block.bTerminator == BlockTerminator::Conditional || inst->operation == LiftedOperation::JUMP)))
                continue;
            if (const auto *made = m_defsByInstruction.find(inst); made != DefinitionsByInstruction::end()) {
                if (std::ranges::all_of(made->second, readInside))
                    continue;
                const bool acts = CanOperationRaise(inst->operation) || inst->operation == LiftedOperation::CALL || inst->operation == LiftedOperation::CALLFB ||
                                  inst->operation == LiftedOperation::NAMECALL || inst->operation == LiftedOperation::NAMECALLUDATA;
                if (acts || !ShouldInline(inst))
                    return false;
                continue;
            }
            // a store outlives the test, unless it fills a constructor printed there
            const bool list = inst->operation == LiftedOperation::SETLIST;
            const bool store = list || inst->operation == LiftedOperation::SETTABLE || inst->operation == LiftedOperation::SETTABLEKS ||
                               inst->operation == LiftedOperation::SETTABLEN;
            if (!store || !StoreTargetsFreshTable(inst) || !RendersInline(inst) || !readInside(valueOf(inst->operands[list ? 0 : 1])))
                return false;
        }
    }
    return true;
}

std::optional<ASTLifter::OrChainInfo> ASTLifter::DetectOrChain(uint32_t headerId, bool build) {
    // A `build` call always follows its own `build == false` probe of the same header, so the probe's
    // structure is still current: skip the guard region and the shape walk it would repeat.
    const bool reuseProbe = build && m_cfChainShape.pending && m_cfChainShape.headerId == headerId;
    if (!reuseProbe)
        m_cfChainShape = CfChainShape{};
    if (!reuseProbe)
        if (auto guard = DetectGuardRegion(headerId, build)) {
            return guard;
        }
    const auto &blocks = m_currentFunction->basicBlocks;
    if (headerId >= blocks.size())
        return std::nullopt;
    const auto &head = blocks[headerId];
    if (!Branches(headerId) || !Decides(head))
        return std::nullopt;

    // The shared OR target is the head's jump-to-true edge. Every link of the
    // chain must reach this same block.
    const uint32_t body = head.ifStatementTrue.value();
    // A block whose phi output is read later merges a value, not just control flow: walking past it
    // would drop that value (its stores and the branch that produced them) and hand the rest to the
    // wrong arm. Only a block that carries no observable merge is a pure control-flow trampoline.
    const auto carriesMergedValue = [&](uint32_t id) {
        if (id >= blocks.size())
            return true;
        for (const auto &phi : blocks[id].phiNodes) {
            if (phi.operands.empty() || phi.operands[0].type != LiftedOperandType::Register)
                continue;
            const SSARef merged{static_cast<uint8_t>(phi.operands[0].value.reg), phi.operands[0].ssaVersion};
            const auto users = m_currentFunction->users.find(merged);
            if (users != m_currentFunction->users.end() && !users->second.empty())
                return true;
        }
        return false;
    };
    // Trampolines only move control: unconditional jumps and constant boolean loads that
    // skip forward. Shuffled layouts put short-circuit operands behind such blocks.
    const auto isTrampoline = [&](uint32_t id) {
        if (id >= blocks.size())
            return false;
        const auto &b = blocks[id];
        if (b.bType == BlockType::IfHeader || b.successors.size() != 1 || EndsOpenPass(id) || carriesMergedValue(id))
            return false;
        for (const LiftedInstruction *inst = b.lpHead; inst && inst <= b.lpTail; ++inst)
            if (inst->operation != LiftedOperation::NOP && inst->operation != LiftedOperation::JUMP && inst->operation != LiftedOperation::LOADNJUMP &&
                inst->operation != LiftedOperation::PHI)
                return false;
        return true;
    };
    // A test on a boolean constant always takes one edge.
    const auto constantTaken = [&](uint32_t id, uint32_t &target, bool requireFalse) {
        if (id >= blocks.size())
            return false;
        const auto &b = blocks[id];
        if (b.bType != BlockType::IfHeader || !b.lpTail || !Decides(b))
            return false;
        if ((b.lpTail->operation != LiftedOperation::JUMPIF && b.lpTail->operation != LiftedOperation::JUMPIFNOT) || b.lpTail->operands.empty() ||
            b.lpTail->operands[0].type != LiftedOperandType::Register)
            return false;
        const auto &tested = b.lpTail->operands[0];
        const auto *definition = m_currentFunction->GetDefinition(tested);
        // a closure may have written a captured one since
        if (!definition || definition->operands.size() < 2 ||
            (definition->operation != LiftedOperation::LOAD && definition->operation != LiftedOperation::LOADNJUMP) ||
            m_referenceCapturedValues.contains({static_cast<uint8_t>(tested.value.reg), tested.ssaVersion}))
            return false;
        // Skipping the block as a chain link is only sound when the block does nothing but load the
        // tested constant and branch: a value diamond's join can carry stores of its own, and walking
        // past it drops them (and hands the rest of the block to the wrong arm).
        for (const LiftedInstruction *inst = b.lpHead; inst && inst < b.lpTail; ++inst) {
            if (inst->operation == LiftedOperation::NOP || inst->operation == LiftedOperation::PHI || inst == definition)
                continue;
            return false;
        }
        // The loaded constant is the short-circuit value itself when a phi merges it; skipping the
        // block would drop the value the expression produces, not just a control-flow detour.
        if (m_currentFunction->IsConsumedByPhi(b.lpTail->operands[0]))
            return false;
        const auto &source = definition->operands[1];
        bool value = false;
        if (source.type == LiftedOperandType::ImmediateBool) {
            value = source.value.imm.b;
        } else if (source.type == LiftedOperandType::ImmediateConstant) {
            const auto &constant = ConstantAt(source.value.imm.k);
            if (constant.kType != LUA_TBOOLEAN)
                return false;
            value = std::get<bool>(constant.constantData);
        } else {
            return false;
        }
        if (requireFalse && value)
            return false;
        const bool taken = b.lpTail->operation == LiftedOperation::JUMPIF ? value : !value;
        target = taken ? b.ifStatementTrue.value() : b.ifStatementFalse.value();
        return true;
    };
    const auto advanceTrampolines = [&](uint32_t start, bool requireFalseConstant, std::set<uint32_t> &skipped, bool &sawConstant) {
        uint32_t next = start;
        for (int hops = 0; hops < 64 && next < blocks.size(); ++hops) {
            uint32_t taken;
            if (isTrampoline(next)) {
                skipped.insert(next);
                next = blocks[next].successors.front();
                continue;
            }
            if (constantTaken(next, taken, requireFalseConstant)) {
                skipped.insert(next);
                sawConstant = true;
                next = taken;
                continue;
            }
            break;
        }
        return next < blocks.size() ? next : InvalidBlockId;
    };
    const auto truthyClosure = [&](uint32_t id) -> const LiftedInstruction * {
        if (id >= blocks.size())
            return nullptr;
        const auto &b = blocks[id];
        if (!b.lpTail || (b.lpTail->operation != LiftedOperation::JUMPIF && b.lpTail->operation != LiftedOperation::JUMPIFNOT) || b.lpTail->operands.empty() ||
            b.lpTail->operands[0].type != LiftedOperandType::Register)
            return nullptr;
        for (auto *inst = b.lpHead; inst && inst < b.lpTail; ++inst)
            if ((inst->operation == LiftedOperation::NEWCLOSURE || inst->operation == LiftedOperation::DUPCLOSURE) && !inst->operands.empty() &&
                inst->operands[0].type == LiftedOperandType::Register && inst->operands[0].value.reg == b.lpTail->operands[0].value.reg &&
                inst->operands[0].ssaVersion == b.lpTail->operands[0].ssaVersion) {
                // `x and function() end or y` also carries the closure out as the value; only a bare test folds to true
                const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(inst->operands[0].value.reg), inst->operands[0].ssaVersion});
                if (users != m_currentFunction->users.end() && std::ranges::any_of(users->second, [&](const auto *user) { return user != b.lpTail; }))
                    return nullptr;
                return inst;
            }
        return nullptr;
    };
    // Structure confirmed. Lift each link's condition (the condition under which it reaches
    // `body`) and OR-fold left to right.
    const auto buildChainCondition = [&](const std::vector<std::pair<uint32_t, bool>> &links) -> std::shared_ptr<Expression> {
        std::vector<std::shared_ptr<Expression>> conditions;
        conditions.reserve(links.size());
        for (const auto &[blockId, invert] : links) {
            auto c = truthyClosure(blockId)
                         ? std::shared_ptr<Expression>(Fission::MakeShared<BooleanLiteralNode>(blocks[blockId].lpTail->operation == LiftedOperation::JUMPIF))
                         : LiftCondition(blocks[blockId].lpTail);
            if (invert)
                c = InvertCondition(c);
            conditions.push_back(std::move(c));
        }
        while (conditions.size() > 1) {
            std::vector<std::shared_ptr<Expression>> next;
            next.reserve((conditions.size() + 1) / 2);
            for (size_t i = 0; i < conditions.size(); i += 2) {
                if (i + 1 == conditions.size())
                    next.push_back(std::move(conditions[i]));
                else
                    next.push_back(Fission::MakeShared<BinaryExpressionNode>("or", std::move(conditions[i]), std::move(conditions[i + 1])));
            }
            conditions = std::move(next);
        }
        return std::move(conditions.front());
    };
    if (reuseProbe) {
        CfChainShape shape = std::move(m_cfChainShape);
        m_cfChainShape = CfChainShape{};
        return OrChainInfo{buildChainCondition(shape.links), shape.body, shape.elseIdx, std::move(shape.chainBlocks)};
    }
    const auto pureJumpTrampoline = [&](uint32_t id) {
        if (id >= blocks.size())
            return false;
        const auto &b = blocks[id];
        if (b.bType == BlockType::IfHeader || b.successors.size() != 1 || EndsOpenPass(id) || carriesMergedValue(id))
            return false;
        for (const LiftedInstruction *inst = b.lpHead; inst && inst <= b.lpTail; ++inst)
            if (inst->operation != LiftedOperation::NOP && inst->operation != LiftedOperation::JUMP && inst->operation != LiftedOperation::PHI)
                return false;
        return true;
    };
    const auto reachesBody = [&](uint32_t start) {
        uint32_t next = start;
        for (int hops = 0; hops < 8 && next != body && next < blocks.size() && pureJumpTrampoline(next); ++hops)
            next = blocks[next].successors.front();
        return next == body;
    };
    const auto isLink = [&](uint32_t id) {
        if (id >= blocks.size())
            return false;
        const auto &b = blocks[id];
        if (b.bType != BlockType::IfHeader || !Decides(b) || (!reachesBody(b.ifStatementTrue.value()) && !reachesBody(b.ifStatementFalse.value())))
            return false;
        const auto *closure = truthyClosure(id);
        for (auto *inst = b.lpHead; inst && inst < b.lpTail; ++inst)
            if (inst != closure && inst->operation != LiftedOperation::NOP && inst->operation != LiftedOperation::PHI && !RendersInline(inst))
                return false;
        return true;
    };

    // `a or (false and b)` is just `a`: the false edge runs through the constant-false test,
    // which always reaches the statement's continuation. Return the single-term form.
    // A body that only loads a boolean is the true arm of a materialised value (`(a and b)` stores
    // the tested value); folding the false edge away would drop it, so that is a value diamond,
    // not a statement guard.
    const auto booleanValueArm = [&](uint32_t id) {
        if (id >= blocks.size())
            return false;
        const auto &arm = blocks[id];
        if (arm.bType != BlockType::Standard || !arm.lpHead || !arm.lpTail || arm.successors.size() != 1)
            return false;
        bool boolLoad = false;
        for (const LiftedInstruction *inst = arm.lpHead; inst && inst <= arm.lpTail; ++inst) {
            if (inst->operation == LiftedOperation::NOP)
                continue;
            if (inst->operation != LiftedOperation::LOAD && inst->operation != LiftedOperation::MOVE)
                return false;
            boolLoad |= inst->operation == LiftedOperation::LOAD && inst->operands.size() > 1 && inst->operands[1].type == LiftedOperandType::ImmediateBool;
        }
        return boolLoad;
    };
    if (blocks[body].bType != BlockType::IfHeader) {
        std::set<uint32_t> skipped;
        bool sawConstant = false;
        const uint32_t next = advanceTrampolines(head.ifStatementFalse.value(), true, skipped, sawConstant);
        if (sawConstant && next != InvalidBlockId && next != body && !isLink(next) && !booleanValueArm(body) && ConfinedToRegion(skipped, headerId)) {
            OrChainInfo info;
            info.bodyIdx = body;
            info.elseIdx = next;
            info.chainBlocks = {headerId};
            info.passedBlocks.assign(skipped.begin(), skipped.end());
            if (!build)
                return info;
            info.condition = LiftCondition(head.lpTail);
            return info;
        }
    }

    // Structural walk (no condition lifting): follow the run while each link shares `body`.
    struct Link {
        uint32_t blockId;
        bool invert;
    };
    std::vector<Link> links;
    // visited links, stamped per walk; a nested walk falls back to its own set
    const bool stamped = !m_chainWalkActive;
    struct WalkScope {
        bool &active;
        bool owner;
        ~WalkScope() {
            if (owner)
                active = false;
        }
    } walkScope{m_chainWalkActive, stamped};
    m_chainWalkActive = true;
    if (stamped) {
        if (m_chainStamp.size() < blocks.size())
            m_chainStamp.resize(blocks.size(), 0);
        if (++m_chainEpoch == 0) {
            std::ranges::fill(m_chainStamp, 0);
            m_chainEpoch = 1;
        }
    }
    boost::unordered_flat_set<uint32_t> nestedGuard;
    struct Guard {
        ASTLifter &self;
        bool stamped;
        boost::unordered_flat_set<uint32_t> &nested;
        bool contains(uint32_t id) const { return stamped ? id < self.m_chainStamp.size() && self.m_chainStamp[id] == self.m_chainEpoch : nested.contains(id); }
        void insert(uint32_t id) {
            if (stamped)
                self.m_chainStamp[id] = self.m_chainEpoch;
            else
                nested.insert(id);
        }
    } guard{*this, stamped, nestedGuard};
    uint32_t cur = headerId;
    uint32_t elseIdx = InvalidBlockId;
    bool complete = false;
    bool invertedFinal = false;
    bool truthyFinal = false;
    // a link whose fall-through is an earlier link of the run: a walk starting past that link would not stop there
    bool loopsBack = false;

    const auto rejects = [&](size_t linkCount) {
        if (!complete || linkCount < 2 || elseIdx == InvalidBlockId)
            return true;
        // The then-arm must be a statement arm, not a short-circuit link of a materialised value. `x and y`
        // stores the value in a register and tests it, and the join of that test (an immediate successor)
        // merges the tested value on the edge that keeps it. Such a block computes the value the enclosing
        // expression produces; lifting it as a guard would drop that value and hand the rest of the body to
        // the wrong edge. A real arm's test is a plain condition, never merged at its own join.
        if (blocks[body].lpTail && (blocks[body].lpTail->operation == LiftedOperation::JUMPIF || blocks[body].lpTail->operation == LiftedOperation::JUMPIFNOT) &&
            !blocks[body].lpTail->operands.empty() && blocks[body].lpTail->operands[0].type == LiftedOperandType::Register) {
            const auto &tested = blocks[body].lpTail->operands[0];
            for (const uint32_t successor : blocks[body].successors) {
                if (successor >= blocks.size() || successor == elseIdx)
                    continue;
                for (const auto &phi : blocks[successor].phiNodes) {
                    for (size_t i = 1; i < phi.operands.size(); ++i)
                        if (phi.operands[i].type == LiftedOperandType::Register && phi.operands[i].value.reg == tested.value.reg &&
                            phi.operands[i].ssaVersion == tested.ssaVersion)
                            return true;
                }
            }
        }
        if (!invertedFinal && !truthyFinal) {
            // Every link jumps to `body`: an `and` guard, read as `not a or not b`. Only when `body` is a real
            // arm that joins `elseIdx` later; if `body` is itself the join, this is a folded `x = a and b` value.
            const int32_t join = FindMergeBlock(body, elseIdx);
            if (join >= 0 && (static_cast<uint32_t>(join) == body || static_cast<uint32_t>(join) == elseIdx ||
                CanReach(elseIdx, body, static_cast<uint32_t>(join), {headerId})))
                return true;
        }
        return false;
    };

    // A walk from a later link of a rejected run follows the same links to the same end, unless a link's
    // fall-through is also entered from before this start; it then ends there instead.
    if (auto &last = m_rejectedChainWalk; last.blockCount == blocks.size() && last.epoch == m_cfGraphEpoch && last.body == body) {
        if (const auto at = last.position.find(headerId); at != last.position.end() && last.lowestPredecessorAfter[at->second] >= at->second) {
            complete = last.complete;
            elseIdx = last.elseIdx;
            invertedFinal = last.invertedFinal;
            truthyFinal = last.truthyFinal;
            if (rejects(last.lowestPredecessorAfter.size() - at->second))
                return std::nullopt;
            complete = invertedFinal = truthyFinal = false;
            elseIdx = InvalidBlockId;
        }
    }

    std::vector<uint32_t> skippedArms;
    const auto skipPureTrampolines = [&](uint32_t start) {
        std::vector<uint32_t> skipped;
        uint32_t next = start;
        for (int hops = 0; hops < 8 && next != body && pureJumpTrampoline(next); ++hops) {
            skipped.push_back(next);
            next = blocks[next].successors.front();
        }
        return std::pair{next, std::move(skipped)};
    };
    while (cur < blocks.size() && !guard.contains(cur)) {
        const auto &b = blocks[cur];
        if (!b.lpTail || !Decides(b) || !(cur == headerId ? Branches(cur) : b.bType == BlockType::IfHeader && b.bTerminator == BlockTerminator::Conditional) ||
            !b.ifStatementTrue || !b.ifStatementFalse)
            break;

        const uint32_t bt = b.ifStatementTrue.value();
        const uint32_t bf = b.ifStatementFalse.value();
        const auto [trueArm, trueSkipped] = skipPureTrampolines(bt);
        const auto [falseArm, falseSkipped] = skipPureTrampolines(bf);

        if (trueArm == body) {
            links.push_back({cur, false});
            guard.insert(cur);
            skippedArms.insert(skippedArms.end(), trueSkipped.begin(), trueSkipped.end());
            // a test also reached from outside the chain is a join of the enclosing code, not the next term
            const bool enteredFromChain = bf < blocks.size() && std::ranges::all_of(blocks[bf].predecessors, [&](uint32_t p) { return guard.contains(p); });
            if (isLink(bf) && enteredFromChain) {
                if (!guard.contains(bf)) {
                    cur = bf; // fall-through is the next link
                    continue;
                }
                loopsBack = true;
            }
            elseIdx = bf;
            complete = true;
            truthyFinal = truthyClosure(cur) != nullptr;
            break;
        }
        if (falseArm == body) {
            links.push_back({cur, true}); // inverted final term: false edge reaches body
            guard.insert(cur);
            skippedArms.insert(skippedArms.end(), falseSkipped.begin(), falseSkipped.end());
            elseIdx = bt;
            complete = true;
            invertedFinal = true;
            break;
        }
        break; // does not share the body -> end of (non-)chain
    }

    if (rejects(links.size())) {
        if (!loopsBack && links.size() > 2 && std::ranges::none_of(links, [&](const Link &link) { return link.invert && link.blockId != links.back().blockId; })) {
            auto &last = m_rejectedChainWalk;
            last.blockCount = blocks.size();
            last.epoch = m_cfGraphEpoch;
            last.body = body;
            last.elseIdx = elseIdx;
            last.complete = complete;
            last.invertedFinal = invertedFinal;
            last.truthyFinal = truthyFinal;
            last.position.clear();
            for (uint32_t i = 0; i < links.size(); ++i)
                last.position.emplace(links[i].blockId, i);
            last.lowestPredecessorAfter.assign(links.size(), static_cast<uint32_t>(links.size()));
            for (size_t i = links.size() - 1; i-- > 0;) {
                uint32_t lowest = last.lowestPredecessorAfter[i + 1];
                for (const uint32_t pred : blocks[links[i + 1].blockId].predecessors)
                    if (const auto at = last.position.find(pred); at != last.position.end())
                        lowest = std::min(lowest, at->second);
                last.lowestPredecessorAfter[i] = lowest;
            }
            // an inverted final link tests another body; a walk cannot start there
            if (invertedFinal)
                last.position.erase(links.back().blockId);
        }
        return std::nullopt;
    }

    OrChainInfo info;
    info.bodyIdx = body;
    info.elseIdx = elseIdx;
    info.chainBlocks.reserve(links.size() + skippedArms.size());
    for (const auto &lk : links)
        info.chainBlocks.push_back(lk.blockId);
    info.chainBlocks.insert(info.chainBlocks.end(), skippedArms.begin(), skippedArms.end());
    if (!ConfinedToRegion({info.chainBlocks.begin(), info.chainBlocks.end()}, headerId))
        return std::nullopt;
    if (!build) {
        m_cfChainShape.pending = true;
        m_cfChainShape.headerId = headerId;
        m_cfChainShape.body = body;
        m_cfChainShape.elseIdx = elseIdx;
        m_cfChainShape.links.clear();
        for (const auto &lk : links)
            m_cfChainShape.links.emplace_back(lk.blockId, lk.invert);
        m_cfChainShape.chainBlocks = info.chainBlocks;
        return info;
    }

    std::vector<std::pair<uint32_t, bool>> walkLinks;
    walkLinks.reserve(links.size());
    for (const auto &lk : links)
        walkLinks.emplace_back(lk.blockId, lk.invert);
    info.condition = buildChainCondition(walkLinks);
    return info;
}

bool ASTLifter::LeavesEmptyArm(const BasicBlock &test) const {
    const auto &code = m_currentFunction->lpLiftedFunction->instructions;
    for (auto at = static_cast<size_t>(test.lpTail->instructionIndex) + 1; at < code.size() && code[at].operation == LiftedOperation::NOP; ++at)
        if (!code[at].operands.empty())
            return true;
    return false;
}

bool ASTLifter::JumpsPastEmptyArm(const BasicBlock &test, uint32_t join) const {
    const auto &blocks = m_currentFunction->basicBlocks;
    return std::ranges::any_of(test.successors, [&](uint32_t id) {
        const auto &arm = blocks[id];
        return arm.lpHead > test.lpTail && arm.lpTail->operation == LiftedOperation::JUMP && std::ranges::equal(arm.successors, std::array{join}) &&
               std::all_of<const LiftedInstruction *>(test.lpTail + 1, arm.lpTail, [](const LiftedInstruction &between) {
                   return between.operation == LiftedOperation::NOP;
               });
    });
}

std::optional<ASTLifter::OrChainInfo> ASTLifter::DetectGuardRegion(uint32_t headerId, bool build) {
    const auto &blocks = m_currentFunction->basicBlocks;
    using Expr = std::shared_ptr<Expression>;

    // Luau computes a condition term other than and/or/not/comparison into one register and tests it once
    // (compileConditionValue -> compileExprAuto): a single-entry region whose paths join at a test block
    // holding the only phi, for that register.
    struct ValueTerm {
        uint32_t test;
        std::set<uint32_t> region;
        std::vector<const LiftedInstruction *> leading;
    };
    // what an instruction writes; the first operand of a call is what it calls
    const auto written = [&](const LiftedInstruction *inst) {
        auto target = inst->operands[0];
        if (const auto *made = m_defsByInstruction.find(inst); made != DefinitionsByInstruction::end() && !made->second.empty()) {
            target.value.reg = made->second.front().regIndex;
            target.ssaVersion = made->second.front().version;
        }
        return target;
    };
    const auto leadsTest = [&](const LiftedInstruction *inst, const BasicBlock &test, const LiftedOperand &joined) {
        if (inst->operands.empty() || inst->operands[0].type != LiftedOperandType::Register || !test.lpTail)
            return false;
        const auto target = written(inst);
        const SSARef ref{static_cast<uint8_t>(target.value.reg), target.ssaVersion};
        const auto users = m_currentFunction->users.find(ref);
        if (users == m_currentFunction->users.end() || users->second.size() != 1 || users->second.front() != test.lpTail)
            return false;
        const auto &operands = test.lpTail->operands;
        const auto at = [&](uint8_t reg, int32_t version) {
            return std::ranges::find_if(operands, [&](const LiftedOperand &operand) {
                return operand.type == LiftedOperandType::Register && operand.value.reg == reg && operand.ssaVersion == version;
            });
        };
        const auto own = at(ref.regIndex, ref.version), merged = at(static_cast<uint8_t>(joined.value.reg), joined.ssaVersion);
        return own != operands.end() && merged != operands.end() && own < merged;
    };
    const auto makesClosure = [&](const LiftedOperand &operand) {
        const auto *definition = operand.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(operand) : nullptr;
        return definition && (definition->operation == LiftedOperation::NEWCLOSURE || definition->operation == LiftedOperation::DUPCLOSURE);
    };
    // the value read as an expression; a function is not built here, so it stands as `true` where only that is asked of it.
    // What the term does not make itself is printed where it was made, unless that leaves it to its reader
    const auto valueAt = [&](const ValueTerm &term, const LiftedOperand &operand, bool build) -> std::optional<Expr> {
        if (makesClosure(operand)) {
            if (!UsedOnlyAsTruthiness(SSARef{static_cast<uint8_t>(operand.value.reg), operand.ssaVersion}))
                return std::nullopt;
            return build ? Expr(Fission::MakeShared<BooleanLiteralNode>(true)) : Expr{};
        }
        if (!build)
            return Expr{};
        const auto *definition = operand.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(operand) : nullptr;
        const int32_t made = definition ? DefinitionBlock(definition) : -1;
        return LiftExpression(operand, made >= 0 && term.region.contains(static_cast<uint32_t>(made)));
    };
    // rebuilds the value flowing from `x` into `join`; with build == false it only checks the shape
    std::map<std::pair<uint32_t, uint32_t>, Expr> valueMemo;
    std::function<std::optional<Expr>(const ValueTerm &, uint32_t, uint32_t, bool)> valueOf;
    const auto edgeValue = [&](const ValueTerm &term, uint32_t from, uint32_t join, bool build) -> std::optional<Expr> {
        const auto &target = blocks[join];
        const auto at = std::ranges::find(target.predecessors, from);
        const auto index = static_cast<size_t>(at - target.predecessors.begin()) + 1;
        if (at == target.predecessors.end() || target.phiNodes.size() != 1 || index >= target.phiNodes.front().operands.size())
            return std::nullopt;
        return valueAt(term, target.phiNodes.front().operands[index], build);
    };
    const auto diamond = [&](const ValueTerm &term, uint32_t x, uint32_t join, bool build) -> std::optional<Expr> {
        const auto &block = blocks[x];
        const uint32_t yesArm = *block.ifStatementTrue, noArm = *block.ifStatementFalse;
        const auto arm = [&](uint32_t target) { return target == join ? edgeValue(term, x, join, build) : valueOf(term, target, join, build); };
        const auto *tail = block.lpTail;
        // `r = a; JUMPIF(NOT) r -> join` keeps `a` as the value on that edge: `a or rest` / `a and rest`
        if ((tail->operation == LiftedOperation::JUMPIF || tail->operation == LiftedOperation::JUMPIFNOT) && !tail->operands.empty() &&
            tail->operands[0].type == LiftedOperandType::Register && (yesArm == join || noArm == join)) {
            const auto &target = blocks[join];
            const auto at = std::ranges::find(target.predecessors, x);
            const auto index = static_cast<size_t>(at - target.predecessors.begin()) + 1;
            if (at != target.predecessors.end() && target.phiNodes.size() == 1 && index < target.phiNodes.front().operands.size()) {
                const auto &input = target.phiNodes.front().operands[index];
                if (input.type == LiftedOperandType::Register && input.value.reg == tail->operands[0].value.reg &&
                    input.ssaVersion == tail->operands[0].ssaVersion) {
                    const bool truthyToJoin = (tail->operation == LiftedOperation::JUMPIF) == (yesArm == join);
                    const auto left = valueAt(term, tail->operands[0], build);
                    const auto rest = left ? arm(yesArm == join ? noArm : yesArm) : std::nullopt;
                    if (!rest)
                        return std::nullopt;
                    return build ? Expr(Fission::MakeShared<BinaryExpressionNode>(truthyToJoin ? "or" : "and", *left, *rest)) : Expr{};
                }
            }
        }
        if (std::ranges::any_of(tail->operands, makesClosure))
            return std::nullopt;
        Expr condition = build ? LiftCondition(tail) : Expr{};
        auto yes = arm(yesArm);
        auto no = yes ? arm(noArm) : std::nullopt;
        if (!yes || !no)
            return std::nullopt;
        if (!build)
            return Expr{};
        // a comparison already is the boolean its `true`/`false` arms spell out
        const auto literal = [](const Expr &value, bool expected) {
            const auto boolean = AsLiteral<BooleanLiteralNode>(value);
            return boolean && boolean->value == expected;
        };
        bool laidOutFirst = yesArm < noArm;
        if (const auto negated = NodeCast<UnaryExpressionNode>(condition); negated && negated->op == "not " && IsComparison(negated->operand)) {
            condition = negated->operand;
            std::swap(yes, no);
            laidOutFirst = !laidOutFirst;
        }
        const bool boolean = YieldsBoolean(condition);
        if (boolean && literal(*yes, true) && literal(*no, false))
            return condition;
        if (boolean && literal(*no, false))
            return Expr(Fission::MakeShared<BinaryExpressionNode>("and", condition, *yes));
        if (boolean && literal(*yes, true))
            return Expr(Fission::MakeShared<BinaryExpressionNode>("or", condition, *no));
        // both ways end in one value: `c and a or b`
        const auto endsIn = [](const Expr &value, const Expr &last, const char *op) -> Expr {
            const auto either = NodeCast<BinaryExpressionNode>(value);
            return either && either->op == op && either->right == last ? either->left : nullptr;
        };
        if (const auto first = endsIn(*yes, *no, "or"))
            return Expr(Fission::MakeShared<BinaryExpressionNode>("or", Fission::MakeShared<BinaryExpressionNode>("and", condition, first), *no));
        if (const auto first = endsIn(*no, *yes, "and"))
            return Expr(Fission::MakeShared<BinaryExpressionNode>("and", Fission::MakeShared<BinaryExpressionNode>("or", condition, first), *yes));
        // the arm laid out first is the one written after `then`
        return Expr(
            laidOutFirst ? Fission::MakeShared<IfExpressionNode>(condition, *yes, *no)
                         : Fission::MakeShared<IfExpressionNode>(InvertCondition(condition), *no, *yes)
        );
    };
    valueOf = [&](const ValueTerm &term, uint32_t x, uint32_t join, bool build) -> std::optional<Expr> {
        if (x == join || !term.region.contains(x))
            return std::nullopt;
        if (build)
            if (const auto memo = valueMemo.find({x, join}); memo != valueMemo.end())
                return memo->second;
        const auto &block = blocks[x];
        std::optional<Expr> result;
        if (block.bTerminator == BlockTerminator::Conditional) {
            if (!block.ifStatementTrue || !block.ifStatementFalse)
                return std::nullopt;
            const int32_t inner = FindMergeBlock(*block.ifStatementTrue, *block.ifStatementFalse);
            if (inner < 0)
                return std::nullopt;
            if (static_cast<uint32_t>(inner) == join) {
                result = diamond(term, x, join, build);
            } else {
                // an inner value (a nested if-expression or and/or) joins first; its phi reads as that value
                const auto innerId = static_cast<uint32_t>(inner);
                if (!term.region.contains(innerId) || blocks[innerId].phiNodes.size() != 1)
                    return std::nullopt;
                const auto innerValue = diamond(term, x, innerId, build);
                if (!innerValue)
                    return std::nullopt;
                if (build) {
                    const auto &out = blocks[innerId].phiNodes.front().operands[0];
                    m_valueTermOverrides[SSARef{static_cast<uint8_t>(out.value.reg), out.ssaVersion}] = *innerValue;
                }
                result = valueOf(term, innerId, join, build);
            }
        } else {
            if (block.successors.size() != 1)
                return std::nullopt;
            const uint32_t next = block.successors.front();
            result = next == join ? edgeValue(term, x, join, build) : valueOf(term, next, join, build);
        }
        if (build && result)
            valueMemo[{x, join}] = *result;
        return result;
    };
    // The one instruction a rebuilt value is printed for, null when none is; nullopt when it would be printed twice. The test of
    // `value or rest` and the merge its jump keeps the value for are printed as one.
    const auto soleReader = [&](const LiftedOperand &value) -> std::optional<const LiftedInstruction *> {
        const auto reads = [&](const LiftedOperand &operand) {
            return operand.type == LiftedOperandType::Register && operand.value.reg == value.value.reg && operand.ssaVersion == value.ssaVersion;
        };
        std::set<const LiftedInstruction *> readers;
        if (const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(value.value.reg), value.ssaVersion});
            users != m_currentFunction->users.end())
            for (const auto *user : users->second)
                if (!IsFastCall(user->operation) && (user->operation != LiftedOperation::PHI || m_livePhis.contains(user)))
                    readers.insert(user);
        const LiftedInstruction *test = nullptr, *merge = nullptr;
        for (const auto *reader : readers) {
            if (std::ranges::count_if(reader->operands, reads) > 1)
                return std::nullopt;
            if (reader->operation == LiftedOperation::PHI)
                merge = reader;
            else if (reader->operation == LiftedOperation::JUMPIF || reader->operation == LiftedOperation::JUMPIFNOT)
                test = reader;
        }
        if (readers.empty())
            return nullptr;
        if (readers.size() == 1)
            return *readers.begin();
        if (readers.size() > 2 || !test || !merge)
            return std::nullopt;
        const int32_t join = DefinitionBlock(merge);
        const auto input = static_cast<size_t>(std::ranges::find_if(merge->operands, reads) - merge->operands.begin());
        if (join < 0 || input < 1 || input > blocks[join].predecessors.size() || static_cast<int32_t>(blocks[join].predecessors[input - 1]) != BlockOf(test))
            return std::nullopt;
        return test;
    };
    // whether the value `inst` makes in block `id` is printed exactly when `inst` runs, or can be printed any number of times
    const auto printsAsRun = [&](const LiftedInstruction *inst, uint32_t id) {
        switch (inst->operation) {
        case LiftedOperation::LOAD:
        case LiftedOperation::LOADNJUMP:
        case LiftedOperation::NEWCLOSURE:
        case LiftedOperation::DUPCLOSURE:
            return true;
        case LiftedOperation::MOVE:
            if (const auto *source = m_currentFunction->GetDefinition(inst->operands[1]); !source || !ShouldInline(source))
                return true;
            break;
        default:
            break;
        }
        const auto reader = soleReader(written(inst));
        if (!reader || !*reader)
            return false;
        const int32_t readAt = DefinitionBlock(*reader);
        uint32_t at = id;
        while (static_cast<int32_t>(at) != readAt && blocks[at].bTerminator != BlockTerminator::Conditional && blocks[at].successors.size() == 1 &&
               blocks[at].successors.front() > at && blocks[at].successors.front() < blocks.size())
            at = blocks[at].successors.front();
        return static_cast<int32_t>(at) == readAt;
    };
    // whether the call or sum around the joined value evaluates `inst` ahead of it, as it does what else acts after `inst`: `f(a and g(a) or b)`
    const auto leadsValue = [&](const LiftedInstruction *inst, const BasicBlock &entry, uint32_t testId) {
        const auto &test = blocks[testId];
        const auto meeting = MeetingOf(*inst, test.phiNodes.front());
        if (!meeting || !meeting->firstAhead || meeting->at == test.lpTail || BlockOf(meeting->at) != static_cast<int32_t>(testId))
            return false;
        const auto acts = [&](const LiftedInstruction &at) { return !IsFastCall(at.operation) && (CanOperationRaise(at.operation) || RunsCode(at)); };
        const auto follows = [&](const LiftedInstruction &at) {
            const auto order = MeetingOf(*inst, at);
            return order && order->firstAhead;
        };
        const auto staysAhead = [&](const LiftedInstruction &at) {
            const auto readers = ReadersUp(at);
            return std::ranges::none_of(readers, [&](const auto &reader) { return BlockOf(reader.first) == static_cast<int32_t>(testId); });
        };
        return std::all_of<const LiftedInstruction *>(
                   inst + 1, entry.lpTail, [&](const LiftedInstruction &at) { return !acts(at) || follows(at) || staysAhead(at); }
               ) &&
               std::all_of<const LiftedInstruction *>(test.lpHead, meeting->at, [&](const LiftedInstruction &at) { return !acts(at) || follows(at); });
    };
    const auto detectValueTerm = [&](uint32_t entryId) -> std::optional<ValueTerm> {
        const auto &entry = blocks[entryId];
        if (entry.bTerminator != BlockTerminator::Conditional || !entry.ifStatementTrue || !entry.ifStatementFalse)
            return std::nullopt;
        const int32_t join = FindMergeBlock(*entry.ifStatementTrue, *entry.ifStatementFalse);
        if (join < 0 || static_cast<uint32_t>(join) <= entryId)
            return std::nullopt;
        auto testId = static_cast<uint32_t>(join);
        // a value tested only to pick an enclosing value (`if (if b then x else y) then 1 else 2`) belongs to that outer term
        for (int depth = 0; depth < 8; ++depth) {
            const auto &inner = blocks[testId];
            if (inner.bType != BlockType::IfHeader || !inner.ifStatementTrue || !inner.ifStatementFalse || inner.phiNodes.size() != 1)
                break;
            const auto &out = inner.phiNodes.front().operands[0];
            const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(out.value.reg), out.ssaVersion});
            if (users == m_currentFunction->users.end())
                break;
            // `(x and y) == (z or w)`: the first value joins, then the second, and the comparison reads both
            if (users->second.size() == 1 && users->second.front() != inner.lpTail) {
                const int32_t later = BlockOf(users->second.front());
                if (later <= static_cast<int32_t>(testId))
                    break;
                const auto &comparison = blocks[later];
                if (comparison.bType != BlockType::IfHeader || comparison.phiNodes.size() != 1 ||
                    comparison.bTerminator != BlockTerminator::Conditional ||
                    !leadsTest(&inner.phiNodes.front(), comparison, comparison.phiNodes.front().operands[0]))
                    break;
                testId = static_cast<uint32_t>(later);
                continue;
            }
            if (!std::ranges::all_of(users->second, [&](const LiftedInstruction *user) { return user == inner.lpTail; }))
                break;
            const int32_t outer = FindMergeBlock(*inner.ifStatementTrue, *inner.ifStatementFalse);
            if (outer <= static_cast<int32_t>(testId) || static_cast<size_t>(outer) >= blocks.size())
                break;
            const auto &candidate = blocks[outer];
            if (candidate.bType != BlockType::IfHeader || candidate.phiNodes.size() != 1 || candidate.bTerminator != BlockTerminator::Conditional)
                break;
            testId = static_cast<uint32_t>(outer);
        }
        const auto &test = blocks[testId];
        if (test.bType != BlockType::IfHeader || !test.ifStatementTrue || !test.ifStatementFalse || test.phiNodes.size() != 1 || !test.lpTail ||
            test.bTerminator != BlockTerminator::Conditional)
            return std::nullopt;
        const auto &phiOut = test.phiNodes.front().operands[0];
        const int32_t valueReg = phiOut.value.reg;
        if (KeptInLocal(SSARef{static_cast<uint8_t>(valueReg), phiOut.ssaVersion}))
            return std::nullopt;
        ValueTerm term{testId, {}, {}};
        std::vector<uint32_t> walk{entryId};
        while (!walk.empty()) {
            const uint32_t id = walk.back();
            walk.pop_back();
            if (id == testId || term.region.contains(id))
                continue;
            if (id < entryId || id > testId || term.region.size() >= 16)
                return std::nullopt;
            const auto &block = blocks[id];
            // a nested value joins in its own block, read only by that block's test or as the test's earlier operand
            const auto innerJoin = [&] {
                const auto &out = block.phiNodes.front().operands[0];
                const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(out.value.reg), out.ssaVersion});
                return block.bTerminator == BlockTerminator::Conditional && users != m_currentFunction->users.end() &&
                       (std::ranges::all_of(users->second, [&](const LiftedInstruction *user) { return user == block.lpTail; }) ||
                        leadsTest(&block.phiNodes.front(), test, phiOut));
            };
            if (!block.lpHead || block.successors.empty() || block.phiNodes.size() > 1 ||
                (block.phiNodes.size() == 1 && block.phiNodes.front().operands[0].value.reg != valueReg && !innerJoin()))
                return std::nullopt;
            for (const uint32_t successor : block.successors) {
                if (successor <= id)
                    return std::nullopt;
                walk.push_back(successor);
            }
            term.region.insert(id);
        }
        // entered only through the entry, left only through the test
        for (const uint32_t id : term.region)
            if (id != entryId)
                for (const uint32_t pred : blocks[id].predecessors)
                    if (!term.region.contains(pred))
                        return std::nullopt;
        for (const uint32_t pred : test.predecessors)
            if (!term.region.contains(pred))
                return std::nullopt;
        // the joined value is read only by the test
        if (const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(valueReg), phiOut.ssaVersion});
            users != m_currentFunction->users.end())
            for (const auto *user : users->second)
                if (BlockOf(user) != static_cast<int32_t>(testId))
                    return std::nullopt;
        if (!soleReader(phiOut) || std::ranges::any_of(term.region, [&](uint32_t id) {
                return id != entryId && !blocks[id].phiNodes.empty() && !soleReader(blocks[id].phiNodes.front().operands[0]);
            }))
            return std::nullopt;
        // every write of the value register is a value the expression reads; everything else inlines into it
        std::set<std::pair<int32_t, int32_t>> readVersions;
        for (const uint32_t id : term.region) {
            for (const auto &phi : blocks[id].phiNodes)
                for (size_t i = 1; i < phi.operands.size(); ++i)
                    readVersions.insert({phi.operands[0].value.reg, phi.operands[i].ssaVersion});
            const auto *tail = blocks[id].lpTail;
            if ((tail->operation == LiftedOperation::JUMPIF || tail->operation == LiftedOperation::JUMPIFNOT) && !tail->operands.empty() &&
                tail->operands[0].type == LiftedOperandType::Register && tail->operands[0].value.reg == valueReg)
                readVersions.insert({valueReg, tail->operands[0].ssaVersion});
        }
        for (size_t i = 1; i < test.phiNodes.front().operands.size(); ++i)
            readVersions.insert({valueReg, test.phiNodes.front().operands[i].ssaVersion});
        std::vector<uint32_t> checked(term.region.begin(), term.region.end());
        checked.push_back(testId);
        for (const uint32_t id : checked) {
            const auto &block = blocks[id];
            for (const LiftedInstruction *inst = block.lpHead; inst && inst <= block.lpTail; ++inst) {
                if (inst->operation == LiftedOperation::NOP || inst->operation == LiftedOperation::PHI)
                    continue;
                if (inst == block.lpTail && (block.bTerminator == BlockTerminator::Conditional || inst->operation == LiftedOperation::JUMP))
                    continue;
                if (id != testId && m_defsByInstruction.contains(inst) && !inst->operands.empty() && inst->operands[0].type == LiftedOperandType::Register) {
                    const auto target = written(inst);
                    if (readVersions.contains({target.value.reg, target.ssaVersion})) {
                        if (!printsAsRun(inst, id))
                            return std::nullopt;
                        continue;
                    }
                    // a temporary the term reads before reusing the register (`b % 4 == 0` evaluated into it) inlines like any other
                    if (target.value.reg == valueReg) {
                        const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(valueReg), target.ssaVersion});
                        if (users == m_currentFunction->users.end() || !std::ranges::all_of(users->second, [&](const LiftedInstruction *user) {
                                const int32_t at = BlockOf(user);
                                return user->operation != LiftedOperation::PHI && at >= 0 &&
                                       (term.region.contains(static_cast<uint32_t>(at)) || static_cast<uint32_t>(at) == testId);
                            }))
                            return std::nullopt;
                    }
                }
                if (!RendersInline(inst)) {
                    // the test's operand computed ahead of the term renders ahead of it too: `(b % 4 == 0) == (b ~= 255 and c)`;
                    // a function kept in a local needs its declaration
                    if (id == entryId && !makesClosure(written(inst)) && (leadsTest(inst, test, phiOut) || leadsValue(inst, block, testId))) {
                        term.leading.push_back(inst);
                        continue;
                    }
                    return std::nullopt;
                }
            }
        }
        if (!valueOf(term, entryId, testId, false))
            return std::nullopt;
        return term;
    };

    // an arm's assignment stays an arm even where the variable's only read would print the choice in place
    const auto entersMerge = [&](const LiftedInstruction &inst) {
        const auto made = m_defsByInstruction.find(&inst);
        return made != m_defsByInstruction.end() && std::ranges::any_of(made->second, [&](const SSARef &ref) {
                   const auto users = m_currentFunction->users.find(ref);
                   return users != m_currentFunction->users.end() &&
                          std::ranges::any_of(users->second, [&](const LiftedInstruction *user) { return m_livePhis.contains(user); });
               });
    };
    std::set<uint32_t> headers, leaves, termBlocks, transparent;
    std::map<uint32_t, ValueTerm> valueTerms; // by entry
    std::map<uint32_t, uint32_t> termEntryOf; // test -> entry
    const auto detectTerm = [&](uint32_t entryId) { return detectValueTerm(entryId); };
    enum class Walk { Complete, TooManyExits, Rejected };
    std::set<uint32_t> oneSided;
    // Tests with ids above `lastTerm` are exits rather than terms. An exit is looked at ahead of a test, so a long nest is left at its
    // third exit.
    const auto walk = [&](uint32_t lastTerm) {
        headers.clear();
        leaves.clear();
        termBlocks.clear();
        transparent.clear();
        valueTerms.clear();
        termEntryOf.clear();
        std::vector<uint32_t> pending{headerId};
        const auto follow = [&](const BasicBlock &test) {
            pending.push_back(*test.ifStatementTrue);
            pending.push_back(*test.ifStatementFalse);
            const auto tests = [&](uint32_t id) { return id < blocks.size() && blocks[id].bType == BlockType::IfHeader; };
            if (tests(pending.back()) && !tests(*test.ifStatementTrue))
                std::swap(pending.back(), pending[pending.size() - 2]);
        };
        while (!pending.empty()) {
            const auto id = pending.back();
            pending.pop_back();
            if (id >= blocks.size() || id < headerId || headers.size() > 2048)
                return Walk::Rejected;
            if (leaves.size() > 2)
                return Walk::TooManyExits;
            if (headers.contains(id) || leaves.contains(id) || valueTerms.contains(id))
                continue;
            if (id > lastTerm || oneSided.contains(id)) {
                leaves.insert(id);
                continue;
            }
            if (id != headerId && !termBlocks.contains(id)) {
                const auto term = detectTerm(id);
                if (term && term->test <= lastTerm) {
                    const uint32_t testId = term->test;
                    if (headers.contains(testId) || termBlocks.contains(testId))
                        return Walk::Rejected;
                    termBlocks.insert(term->region.begin(), term->region.end());
                    termBlocks.insert(testId);
                    headers.insert(testId);
                    termEntryOf[testId] = id;
                    if (*blocks[testId].ifStatementTrue <= testId || *blocks[testId].ifStatementFalse <= testId)
                        return Walk::Rejected;
                    follow(blocks[testId]);
                    valueTerms.emplace(id, *term);
                    continue;
                }
            }
            const auto &block = blocks[id];
            if (block.bType == BlockType::Standard && block.successors.size() == 1 && block.phiNodes.empty() && block.lpHead && block.lpTail && !EndsOpenPass(id)) {
                bool inlineOnly = true;
                for (const LiftedInstruction *inst = block.lpHead; inst && inst <= block.lpTail; ++inst)
                    if (inst->operation != LiftedOperation::NOP && inst->operation != LiftedOperation::PHI && inst->operation != LiftedOperation::JUMP &&
                        (!RendersInline(inst) || entersMerge(*inst))) {
                        inlineOnly = false;
                        break;
                    }
                if (inlineOnly) {
                    transparent.insert(id);
                    pending.push_back(block.successors.front());
                    continue;
                }
            }
            // the header's own merges join the code before the `if` (a loop it heads included), not a condition term
            bool conditionOnly = (id == headerId ? Branches(id) : block.bType == BlockType::IfHeader) && block.ifStatementTrue && block.ifStatementFalse &&
                                 (id != headerId || Decides(block)) &&
                                 (block.phiNodes.empty() ||
                                  (id == headerId && std::ranges::all_of(block.predecessors, [&](uint32_t p) { return p < id || BlockDominates(id, p); })));
            if (conditionOnly && id != headerId)
                for (auto *inst = block.lpHead; inst < block.lpTail; ++inst)
                    if (inst->operation != LiftedOperation::NOP && !RendersInline(inst))
                        conditionOnly = false;
            if (!conditionOnly) {
                leaves.insert(id);
                continue;
            }
            headers.insert(id);
            if (*block.ifStatementTrue <= id || *block.ifStatementFalse <= id)
                return Walk::Rejected;
            follow(block);
        }
        return leaves.size() > 2 ? Walk::TooManyExits : Walk::Complete;
    };
    // the then-body may open with its own test; every condition term is emitted before it, so retreat the latest term to an exit
    const auto resolveArm = [&](uint32_t target) {
        for (int hops = 0; hops < 16 && transparent.contains(target) && target < blocks.size() && blocks[target].successors.size() == 1; ++hops)
            target = blocks[target].successors.front();
        return target;
    };
    for (uint32_t lastTerm = InvalidBlockId;;) {
        const auto result = walk(lastTerm);
        if (result == Walk::Rejected)
            return std::nullopt;
        if (result == Walk::Complete) {
            // a test reaching only one exit decides nothing: it opens what follows the condition (an empty `elseif`)
            std::vector<uint32_t> found;
            for (const auto id : headers)
                if (!Decides(blocks[id]))
                    found.push_back(id);
            if (found.size() == 1 && leaves.size() == 1 && leaves.contains(resolveArm(*blocks[found.front()].ifStatementTrue)))
                found.clear();
            for (const auto id : headers) {
                if (id == headerId || leaves.size() != 2)
                    continue;
                std::set<uint32_t> reached, seen{id};
                std::vector<uint32_t> stack{id};
                while (!stack.empty() && reached.size() < 2) {
                    const auto at = stack.back();
                    stack.pop_back();
                    for (const auto next : {*blocks[at].ifStatementTrue, *blocks[at].ifStatementFalse}) {
                        const uint32_t raw = valueTerms.contains(next) ? valueTerms.at(next).test : next;
                        const uint32_t step = resolveArm(raw);
                        if (leaves.contains(step))
                            reached.insert(step);
                        else if (headers.contains(step) && seen.insert(step).second)
                            stack.push_back(step);
                    }
                }
                if (reached.size() < 2)
                    found.push_back(id);
            }
            // with no body, the test ahead of an empty `elseif` arm fails into the next condition
            if (leaves.size() == 1) {
                const uint32_t shared = *leaves.begin();
                for (const auto id : headers) {
                    const auto &test = blocks[id];
                    const uint32_t next = *test.ifStatementTrue == shared ? *test.ifStatementFalse : *test.ifStatementFalse == shared ? *test.ifStatementTrue : InvalidBlockId;
                    if (next != InvalidBlockId && next > id && headers.contains(next) && !oneSided.contains(next) && LeavesEmptyArm(test)) {
                        found.push_back(next);
                        break;
                    }
                }
            }
            const auto marked = oneSided.size();
            oneSided.insert(found.begin(), found.end());
            if (oneSided.size() == marked)
                break;
            continue;
        }
        if (headers.size() < 2)
            return std::nullopt;
        lastTerm = *headers.rbegin() - 1;
    }
    // a condition with no body sends every test to one block; its jumps' polarity tells which read as the `then` side
    const bool bodiless = leaves.size() == 1;
    if (headers.size() < 2 || (leaves.size() != 2 && !bodiless))
        return std::nullopt;
    const auto bareReturn = [&](uint32_t id) {
        const auto &block = blocks[id];
        return block.bType == BlockType::Return && block.lpTail->operands.size() > 1 && block.lpTail->operands[1].value.imm.n == 1 &&
               std::all_of(block.lpHead, block.lpTail + 1, [](const LiftedInstruction &inst) {
                   return inst.operation == LiftedOperation::NOP || inst.operation == LiftedOperation::RETURN;
               });
    };
    if (m_entryReachableOf != m_currentFunction || m_entryReachable.size() != blocks.size()) {
        m_entryReachableOf = m_currentFunction;
        m_entryReachable.assign(blocks.size(), 0);
        if (!blocks.empty()) {
            std::vector<uint32_t> stack{blocks.front().dwBlockId};
            m_entryReachable[stack.front()] = 1;
            while (!stack.empty()) {
                const uint32_t id = stack.back();
                stack.pop_back();
                for (const uint32_t succ : blocks[id].successors)
                    if (succ < blocks.size() && !m_entryReachable[succ]) {
                        m_entryReachable[succ] = 1;
                        stack.push_back(succ);
                    }
            }
        }
    }
    const auto &reachable = m_entryReachable;
    const auto entersFromOutside = [&](uint32_t pred) {
        return !headers.contains(pred) && !transparent.contains(pred) && (pred >= blocks.size() || (reachable[pred] && blocks[pred].bType != BlockType::Dead));
    };
    for (const auto id : headers)
        if (id != headerId && !termEntryOf.contains(id) && std::ranges::any_of(blocks[id].predecessors, entersFromOutside))
            return std::nullopt;
    for (const auto &[entry, term] : valueTerms)
        if (std::ranges::any_of(blocks[entry].predecessors, entersFromOutside))
            return std::nullopt;
    for (const auto id : transparent)
        if (!leaves.contains(resolveArm(id)) && std::ranges::any_of(blocks[id].predecessors, entersFromOutside))
            return std::nullopt;
    std::vector<uint32_t> chainBlocks(headers.begin(), headers.end());
    chainBlocks.insert(chainBlocks.end(), termBlocks.begin(), termBlocks.end());
    chainBlocks.insert(chainBlocks.end(), transparent.begin(), transparent.end());
    if (!ConfinedToRegion({chainBlocks.begin(), chainBlocks.end()}, headerId))
        return std::nullopt;

    uint32_t body = *leaves.begin(), exit = *leaves.rbegin();
    const uint32_t loopExit = m_loopExitStack.empty() ? InvalidBlockId : m_loopExitStack.back();
    const bool exitLeavesIteration = exit == loopExit || (loopExit != InvalidBlockId && blocks[exit].bType == BlockType::LoopLatch && IsInnermostLoopLatch(exit) &&
                                                          std::ranges::find(blocks[exit].successors, loopExit) != blocks[exit].successors.end());
    // when the condition fails into a later test (the next `elseif`), the body is where the last test succeeds into
    const auto opensTest = [&](uint32_t id) {
        return oneSided.contains(id) || (blocks[id].bType == BlockType::IfHeader && blocks[id].bTerminator == BlockTerminator::Conditional);
    };
    const auto &lastTest = blocks[*headers.rbegin()];
    const uint32_t lastYes = resolveArm(*lastTest.ifStatementTrue);
    const uint32_t lastNo = resolveArm(*lastTest.ifStatementFalse);
    const uint32_t succeedsInto = !NegatedJump(*lastTest.lpTail) && leaves.contains(lastYes) ? lastYes : lastNo;
    const bool elseContinues = !bodiless && (LeavesEmptyArm(lastTest) || JumpsPastEmptyArm(lastTest, succeedsInto)) && leaves.contains(succeedsInto) &&
                               opensTest(succeedsInto == body ? exit : body);
    if (elseContinues && succeedsInto != body)
        std::swap(body, exit);
    if (!bodiless && !elseContinues && (bareReturn(body) || exitLeavesIteration))
        std::swap(body, exit);
    // a failed test that skips to the merge with what the variable held before it, as only `if a and b then x = y end` does
    const auto leavesVariable = [&](uint32_t join) {
        return std::ranges::any_of(blocks[join].phiNodes, [&](const LiftedInstruction &phi) {
            for (size_t input = 1; input < phi.operands.size() && input <= blocks[join].predecessors.size(); ++input) {
                const uint32_t from = blocks[join].predecessors[input - 1];
                const auto &kept = phi.operands[input];
                if (!headers.contains(from) || kept.type != LiftedOperandType::Register || kept.ssaVersion < 0)
                    continue;
                const auto *definition = m_currentFunction->GetDefinition(kept);
                // a comparison loads the boolean it stands for ahead of its own jump
                const bool spelled = from == headerId && definition && definition->operation == LiftedOperation::LOAD &&
                                     definition->operands[1].type == LiftedOperandType::ImmediateBool;
                const int32_t made = definition ? DefinitionBlock(definition) : -1;
                const bool older = made < static_cast<int32_t>(headerId) || (made == static_cast<int32_t>(headerId) && !spelled);
                if (older && std::ranges::none_of(blocks[from].lpTail->operands, [&](const LiftedOperand &tested) {
                        return tested.type == LiftedOperandType::Register && tested.value.reg == kept.value.reg && tested.ssaVersion == kept.ssaVersion;
                    }))
                    return true;
            }
            return false;
        });
    };
    // pure value arms fold into one short-circuit value expression further up
    if (const int32_t join = bodiless || oneSided.contains(exit) ? -1 : FindMergeBlock(body, exit); join >= 0) {
        const auto pureArm = [&](uint32_t arm) {
            return arm == static_cast<uint32_t>(join) || IsDuplicableValueArm(arm, join) || IsDuplicablePureRegion(arm, join);
        };
        if (pureArm(body) && pureArm(exit) && !leavesVariable(static_cast<uint32_t>(join)))
            return std::nullopt;
    }

    if (!build)
        return OrChainInfo{nullptr, body, exit, std::move(chainBlocks)};
    const auto binary = [](const char *op, const Expr &lhs, const Expr &rhs) -> Expr { return Fission::MakeShared<BinaryExpressionNode>(op, lhs, rhs); };
    std::map<uint32_t, Expr> conditions;
    const uint32_t thenSide = bodiless ? InvalidBlockId - 1 : body, elseSide = bodiless ? InvalidBlockId - 2 : exit;
    conditions[thenSide] = Fission::MakeShared<BooleanLiteralNode>(true);
    conditions[elseSide] = Fission::MakeShared<BooleanLiteralNode>(false);
    const auto overridesBefore = m_valueTermOverrides;
    struct Test {
        Expr condition;
        uint32_t yes, no;
    };
    std::map<uint32_t, Test> tests;
    bool duplicated = false;
    for (auto it = headers.rbegin(); it != headers.rend(); ++it) {
        const auto &block = blocks[*it];
        const auto termEntry = termEntryOf.find(*it);
        if (termEntry != termEntryOf.end()) {
            for (const auto *leading : valueTerms.at(termEntry->second).leading) {
                const auto target = written(leading);
                m_valueTermOverrides[SSARef{static_cast<uint8_t>(target.value.reg), target.ssaVersion}] = LiftExpression(target, true);
            }
            const auto &out = block.phiNodes.front().operands[0];
            m_valueTermOverrides[SSARef{static_cast<uint8_t>(out.value.reg), out.ssaVersion}] =
                *valueOf(valueTerms.at(termEntry->second), termEntry->second, *it, true);
        }
        auto condition = LiftCondition(block.lpTail);
        // InvertCondition flips a comparison in place; the fold below needs it as lifted
        Expr lifted = condition;
        if (const auto compare = NodeCast<BinaryExpressionNode>(condition); compare && (compare->op == "==" || compare->op == "~="))
            lifted = Fission::MakeShared<BinaryExpressionNode>(*compare);
        // the last test always jumps to the else side
        const auto side = [&](uint32_t target, bool jump) {
            target = resolveArm(target);
            if (!bodiless || target != body)
                return target;
            return !jump ? thenSide : NegatedJump(*block.lpTail) || *block.ifStatementTrue == *block.ifStatementFalse ? elseSide : thenSide;
        };
        const uint32_t yesTarget = side(*block.ifStatementTrue, true), noTarget = side(*block.ifStatementFalse, false);
        auto yes = conditions.at(yesTarget), no = conditions.at(noTarget);
        // a header testing a literal (`c and false`) yields that literal too: only the leaves are decided
        const auto leaf = [&](uint32_t target) -> std::optional<bool> {
            return target == thenSide ? std::optional{true} : target == elseSide ? std::optional{false} : std::nullopt;
        };
        const auto yesBool = leaf(yesTarget), noBool = leaf(noTarget);
        Expr result;
        if (yesBool && noBool && *yesBool != *noBool)
            result = *yesBool ? condition : InvertCondition(condition);
        else if (yesBool && noBool)
            result = Fission::MakeShared<IfExpressionNode>(condition, yes, no);
        else if (yesBool)
            result = *yesBool ? binary("or", condition, no) : binary("and", InvertCondition(condition), no);
        else if (noBool)
            result = *noBool ? binary("or", InvertCondition(condition), yes) : binary("and", condition, yes);
        else if (auto either = NodeCast<BinaryExpressionNode>(no); either && either->op == "or" && either->right == yes)
            result = binary("or", binary("and", InvertCondition(condition), either->left), yes);
        else if (auto either = NodeCast<BinaryExpressionNode>(yes); either && either->op == "or" && either->right == no)
            result = binary("or", binary("and", condition, either->left), no);
        else {
            result = Fission::MakeShared<IfExpressionNode>(condition, yes, no);
            duplicated = true;
        }
        const auto node = [&](uint32_t target) {
            target = resolveArm(target);
            return valueTerms.contains(target) ? valueTerms.at(target).test : target;
        };
        tests[*it] = Test{lifted, node(yesTarget), node(noTarget)};
        conditions[*it] = result;
        if (termEntry != termEntryOf.end())
            conditions[termEntry->second] = result;
    }
    m_valueTermOverrides = overridesBefore;
    // shared tests (`(a and b or c and d) and e`) fold like the compiler emitted them: a test entered only from x and sharing one of
    // x's exits joins x by and/or, until one test remains
    if (duplicated) {
        std::map<uint32_t, int> entries;
        for (const auto &[id, test] : tests) {
            ++entries[test.yes];
            ++entries[test.no];
        }
        for (bool merged = true; merged && tests.size() > 1;) {
            merged = false;
            for (auto &[id, x] : tests) {
                const auto fold = [&](uint32_t next) {
                    const auto found = tests.find(next);
                    if (found == tests.end() || found->first == id || entries[next] != 1)
                        return false;
                    const Test y = found->second;
                    if (x.yes == next && x.no == y.no)
                        x.condition = binary("and", x.condition, y.condition);
                    else if (x.yes == next && x.no == y.yes)
                        x.condition = binary("or", InvertCondition(x.condition), y.condition);
                    else if (x.no == next && x.yes == y.yes)
                        x.condition = binary("or", x.condition, y.condition);
                    else if (x.no == next && x.yes == y.no)
                        x.condition = binary("and", InvertCondition(x.condition), y.condition);
                    else
                        return false;
                    --entries[y.yes == x.yes || y.yes == x.no ? y.yes : y.no];
                    x.yes = y.yes;
                    x.no = y.no;
                    tests.erase(found);
                    return true;
                };
                if (fold(x.yes) || fold(x.no)) {
                    merged = true;
                    break;
                }
            }
        }
        if (tests.size() == 1 && tests.begin()->first == headerId) {
            const auto &only = tests.begin()->second;
            if (only.yes == thenSide && only.no == elseSide)
                return OrChainInfo{only.condition, body, exit, std::move(chainBlocks)};
            if (only.yes == elseSide && only.no == thenSide)
                return OrChainInfo{InvertCondition(only.condition), body, exit, std::move(chainBlocks)};
        }
    }
    return OrChainInfo{conditions.at(headerId), body, exit, std::move(chainBlocks)};
}
