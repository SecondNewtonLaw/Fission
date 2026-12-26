//
// Created by Dottik on 10/12/2025.
//

#include "ASTLifter.hpp"
#include "ASTLifterShared.hpp"
#include "FissionAllocator.hpp"
#include "Analysis/ChunkFacts.hpp"
#include "Analysis/CorrelatedReads.hpp"
#include "LuauIdentifiers.hpp"

#include "AbstractSyntaxTree/Clone.hpp"
#include "AbstractSyntaxTree/Nodes/CommentNode.hpp"
#include "AbstractSyntaxTree/Traversal.hpp"
#include "Rewriters/Conditions.hpp"
#include "Rewriters/DeclarationHoister.hpp"
#include "SSABuilder.hpp"
#include "SafetyGuard.hpp"

const LuauConstant &ASTLifter::ConstantAt(long idx) const {
    const auto &constants = m_currentFunction->lpLiftedFunction->lpDeserialized->constants;
    if (idx < 0 || static_cast<size_t>(idx) >= constants.size())
        throw Fission::DecompilerError("malformed bytecode: constant index outside the constant pool");
    return constants[idx];
}

bool ASTLifter::BindsClassGlobal(const LiftedInstruction &store) const {
    if (store.operation != LiftedOperation::SETGLOBAL || store.operands.size() < 2)
        return false;
    const auto *definition = m_currentFunction->GetDefinition(store.operands[0]);
    if (!definition)
        return false;
    const LiftedOperand *shape = definition->operation == LiftedOperation::NEWCLASS && definition->operands.size() >= 4 ? &definition->operands[3]
                                 : definition->operation == LiftedOperation::LOAD && definition->operands.size() >= 2 ? &definition->operands[1]
                                                                                                                       : nullptr;
    if (!shape || shape->type != LiftedOperandType::ImmediateConstant || !ConstantAt(shape->value.imm.k).IsClassShape())
        return false;
    const auto *name = std::get_if<std::string>(&ConstantAt(store.operands[1].value.imm.k).constantData);
    return name && *name == std::get<LuauClassShape>(ConstantAt(shape->value.imm.k).constantData).className;
}

// Makes the class go by the name its register has.
void ASTLifter::BindClassName(ClassDeclarationNode &declaration, const SSARef &classRef) {
    if (declaration.className.empty())
        return;
    m_currentFunction->SetVariableName(classRef.regIndex, classRef.version, declaration.className);
    if (!declaration.bLocal)
        return;
    declaration.declaredName = declaration.className.substr(0, declaration.className.find(kClassNameMark));
    declaration.className = m_currentFunction->GetVarName(classRef.regIndex, classRef.version);
}

bool ASTLifter::ClassIsLocal(const SSARef &classRef) const {
    const auto users = m_currentFunction->users.find(classRef);
    return users == m_currentFunction->users.end() || std::ranges::none_of(users->second, [&](const LiftedInstruction *user) { return BindsClassGlobal(*user); });
}

#include <algorithm>
#include <coroutine>
#include <cstring>
#include <deque>
#include <exception>
#include <functional>
#include <map>
#include <numeric>
#include <ranges>
#include <set>
#include <unordered_map>
#include <unordered_set>
#include <utility>

// Debug-only: keep this file unoptimized so breakpoints/stepping work on the lifter. In release
// (NDEBUG) it must stay optimized; leaving it off there roughly halves decompile throughput on large
// inputs for byte-identical output.
#ifndef NDEBUG
#if defined(__clang__)
#pragma clang optimize off
#endif
#endif

static std::shared_ptr<BlockStatementNode> CreateBlock(const std::vector<std::shared_ptr<Statement>> &stmts) {
    auto block = Fission::MakeShared<BlockStatementNode>();
    block->body = stmts;
    return block;
}

class ControlFlowTask {
  public:
    using Result = std::vector<std::shared_ptr<Statement>>;

    struct promise_type;
    using Handle = std::coroutine_handle<promise_type>;

    struct FinalAwaiter;

    struct promise_type {
        Handle continuation{};
        Handle *next = nullptr;
        std::optional<Result> result;
        std::exception_ptr error;

        ControlFlowTask get_return_object() noexcept { return ControlFlowTask{Handle::from_promise(*this)}; }
        std::suspend_always initial_suspend() const noexcept { return {}; }
        FinalAwaiter final_suspend() const noexcept;
        void return_value(Result value) { result = std::move(value); }
        void unhandled_exception() noexcept { error = std::current_exception(); }
    };

    struct FinalAwaiter {
        bool await_ready() const noexcept { return false; }
        void await_suspend(Handle handle) const noexcept { *handle.promise().next = handle.promise().continuation; }
        void await_resume() const noexcept {}
    };

    explicit ControlFlowTask(Handle handle) : m_handle(handle) {}
    ControlFlowTask(const ControlFlowTask &) = delete;
    ControlFlowTask &operator=(const ControlFlowTask &) = delete;
    ControlFlowTask(ControlFlowTask &&other) noexcept : m_handle(std::exchange(other.m_handle, {})) {}
    ControlFlowTask &operator=(ControlFlowTask &&other) noexcept {
        if (this != &other) {
            if (m_handle)
                m_handle.destroy();
            m_handle = std::exchange(other.m_handle, {});
        }
        return *this;
    }
    ~ControlFlowTask() {
        if (m_handle)
            m_handle.destroy();
    }

    Result Run() && {
        auto handle = std::exchange(m_handle, {});
        auto next = handle;
        handle.promise().next = &next;
        while (next)
            next.resume();
        if (handle.promise().error) {
            auto error = handle.promise().error;
            handle.destroy();
            std::rethrow_exception(error);
        }
        auto result = std::move(*handle.promise().result);
        handle.destroy();
        return result;
    }

    struct Awaiter {
        Handle handle;

        ~Awaiter() {
            if (handle)
                handle.destroy();
        }

        bool await_ready() const noexcept { return !handle || handle.done(); }
        void await_suspend(Handle continuation) noexcept {
            handle.promise().continuation = continuation;
            handle.promise().next = continuation.promise().next;
            *handle.promise().next = handle;
        }
        Result await_resume() {
            if (handle.promise().error)
                std::rethrow_exception(handle.promise().error);
            return std::move(*handle.promise().result);
        }
    };

    Awaiter operator co_await() && noexcept { return {std::exchange(m_handle, {})}; }

  private:
    Handle m_handle;
};

inline ControlFlowTask::FinalAwaiter ControlFlowTask::promise_type::final_suspend() const noexcept { return {}; }

static std::optional<bool> ConstantOperandTruthy(const AnalyzedFunction &function, const LiftedOperand &operand, int depth) {
    if (depth > 32)
        return std::nullopt;
    if (operand.type == LiftedOperandType::ImmediateNil)
        return false;
    if (operand.type == LiftedOperandType::ImmediateBool)
        return operand.value.imm.b;
    if (operand.type == LiftedOperandType::ImmediateInteger || operand.type == LiftedOperandType::ImmediateConstant) {
        if (operand.type == LiftedOperandType::ImmediateInteger)
            return true;
        const auto &constant = function.lpLiftedFunction->lpDeserialized->constants[static_cast<size_t>(operand.value.imm.k)];
        if (constant.kType == LUA_TNIL)
            return false;
        if (constant.kType == LUA_TBOOLEAN)
            return std::get<bool>(constant.constantData);
        if (constant.kType == LUA_TNUMBER || constant.kType == LUA_TSTRING)
            return true;
        return std::nullopt;
    }
    if (operand.type != LiftedOperandType::Register)
        return std::nullopt;
    const auto *definition = function.GetDefinition(operand);
    if (!definition || definition->operands.size() < 2)
        return std::nullopt;
    switch (definition->operation) {
    case LiftedOperation::LOAD:
    case LiftedOperation::LOADNJUMP:
    case LiftedOperation::MOVE:
        return ConstantOperandTruthy(function, definition->operands[1], depth + 1);
    case LiftedOperation::NOT:
        if (const auto value = ConstantOperandTruthy(function, definition->operands[1], depth + 1))
            return !*value;
        return std::nullopt;
    default:
        return std::nullopt;
    }
}

// A register above the parameters read with no reaching write holds whatever the stack held; the compiler never emits
// one, so any instruction reading it, directly or through a merge with an unwritten arm, refuses the chunk.
static void RefuseUndefinedReads(const AnalyzedFunction &function) {
    const int32_t parameters = function.lpLiftedFunction->lpDeserialized->numparams;
    const auto &instructions = function.lpLiftedFunction->instructions;
    // a multret producer writes a run-time count of registers from its base up
    struct Producer {
        int32_t block, pc, base;
    };
    std::vector<Producer> producers;
    std::vector<int32_t> blockOf(instructions.size(), -1);
    for (const auto &block : function.basicBlocks) {
        if (!block.lpHead || !block.lpTail)
            continue;
        for (const auto *inst = block.lpHead; inst <= block.lpTail; ++inst)
            if (inst->instructionIndex >= 0 && static_cast<size_t>(inst->instructionIndex) < blockOf.size()) {
                blockOf[static_cast<size_t>(inst->instructionIndex)] = static_cast<int32_t>(block.dwBlockId);
                const bool multret = !inst->operands.empty() && inst->operands[0].type == LiftedOperandType::Register &&
                                     (((inst->operation == LiftedOperation::CALL || inst->operation == LiftedOperation::CALLFB) && inst->operands.size() > 2 &&
                                       inst->operands[2].value.imm.n == 0) ||
                                      (inst->operation == LiftedOperation::GETVARARGS && inst->operands.size() > 1 && inst->operands[1].value.imm.n == 0));
                if (multret)
                    producers.push_back({static_cast<int32_t>(block.dwBlockId), inst->instructionIndex, inst->operands[0].value.reg});
            }
    }
    const auto dominates = [&](const Producer &producer, const LiftedInstruction *user) {
        const int32_t userBlock = user->instructionIndex >= 0 && static_cast<size_t>(user->instructionIndex) < blockOf.size()
                                      ? blockOf[static_cast<size_t>(user->instructionIndex)]
                                      : -1;
        if (producer.block < 0 || userBlock < 0)
            return false;
        if (producer.block == userBlock)
            return producer.pc <= user->instructionIndex;
        if (producer.block == 0)
            return true;
        const auto &blocks = function.basicBlocks;
        std::vector<uint8_t> seen(blocks.size(), 0);
        std::vector<uint32_t> pending{0};
        seen[0] = 1;
        while (!pending.empty()) {
            const uint32_t at = pending.back();
            pending.pop_back();
            if (static_cast<int32_t>(at) == userBlock)
                return false;
            if (at >= blocks.size())
                continue;
            for (const uint32_t next : blocks[at].successors)
                if (next < blocks.size() && static_cast<int32_t>(next) != producer.block && !seen[next]) {
                    seen[next] = 1;
                    pending.push_back(next);
                }
        }
        return true;
    };
    // Only paths reachable under constant branch decisions matter: a junk arm behind a constant
    // guard may read a slot no instruction writes, while the live program never enters it.
    std::vector<uint8_t> reachable(function.basicBlocks.size(), 0);
    boost::unordered_flat_map<const LiftedInstruction *, uint32_t> phiOwner;
    if (!function.basicBlocks.empty()) {
        const auto branchTaken = [&](const BasicBlock &block) -> std::optional<bool> {
            const auto *tail = block.lpTail;
            if (!tail || (tail->operation != LiftedOperation::JUMPIF && tail->operation != LiftedOperation::JUMPIFNOT) || tail->operands.empty())
                return std::nullopt;
            const auto value = ConstantOperandTruthy(function, tail->operands[0], 0);
            if (!value)
                return std::nullopt;
            return tail->operation == LiftedOperation::JUMPIF ? *value : !*value;
        };
        std::vector<uint32_t> pending{0};
        reachable[0] = 1;
        while (!pending.empty()) {
            const uint32_t id = pending.back();
            pending.pop_back();
            if (id >= function.basicBlocks.size())
                continue;
            const auto &block = function.basicBlocks[id];
            if (const auto taken = branchTaken(block); taken && block.successors.size() == 2 && block.lpTail && block.lpTail->operands.size() > 1) {
                const auto *target = block.lpTail + static_cast<int32_t>(block.lpTail->operands[1].value.imm.n) + 1;
                uint32_t takenId = UINT32_MAX, fallId = UINT32_MAX;
                for (const uint32_t succ : block.successors) {
                    if (succ >= function.basicBlocks.size())
                        continue;
                    if (function.basicBlocks[succ].lpHead == target)
                        takenId = succ;
                    if (function.basicBlocks[succ].lpHead == block.lpTail + 1)
                        fallId = succ;
                }
                if (takenId != UINT32_MAX && fallId != UINT32_MAX) {
                    const uint32_t next = *taken ? takenId : fallId;
                    if (!reachable[next]) {
                        reachable[next] = 1;
                        pending.push_back(next);
                    }
                    continue;
                }
            }
            for (const uint32_t succ : block.successors)
                if (succ < reachable.size() && !reachable[succ]) {
                    reachable[succ] = 1;
                    pending.push_back(succ);
                }
        }
        for (const auto &block : function.basicBlocks)
            for (const auto &phi : block.phiNodes)
                phiOwner.try_emplace(&phi, block.dwBlockId);
    }

    std::vector<SSARef> work;
    for (const auto &[ref, _] : function.users)
        if (ref.regIndex >= parameters && !function.definitionMap.contains(ref))
            work.push_back(ref);
    boost::unordered_flat_set<SSARef, std::hash<SSARef>> undefined;
    while (!work.empty()) {
        const SSARef ref = work.back();
        work.pop_back();
        if (!undefined.insert(ref).second)
            continue;
        const auto users = function.users.find(ref);
        if (users == function.users.end())
            continue;
        for (const auto *user : users->second) {
            if (user->operation == LiftedOperation::PHI) {
                bool liveInput = true;
                if (const auto owner = phiOwner.find(user); owner != phiOwner.end() && owner->second < function.basicBlocks.size()) {
                    const auto &block = function.basicBlocks[owner->second];
                    liveInput = false;
                    for (size_t input = 1; input < user->operands.size() && input - 1 < block.predecessors.size(); ++input) {
                        const auto &operand = user->operands[input];
                        if (operand.type != LiftedOperandType::Register || operand.value.reg != ref.regIndex || operand.ssaVersion != ref.version)
                            continue;
                        const uint32_t pred = block.predecessors[input - 1];
                        if (pred < reachable.size() && reachable[pred]) {
                            liveInput = true;
                            break;
                        }
                    }
                }
                if (liveInput)
                    work.push_back({user->operands[0].value.reg, user->operands[0].ssaVersion});
                continue;
            }
            const int32_t userBlock = user->instructionIndex >= 0 && static_cast<size_t>(user->instructionIndex) < blockOf.size()
                                          ? blockOf[static_cast<size_t>(user->instructionIndex)]
                                          : -1;
            if (userBlock >= 0 && static_cast<size_t>(userBlock) < reachable.size() && !reachable[userBlock])
                continue;
            int32_t start = -1;
            if ((user->operation == LiftedOperation::CALL || user->operation == LiftedOperation::CALLFB) && user->operands.size() > 2)
                start = user->operands[0].value.reg + 1;
            else if (user->operation == LiftedOperation::RETURN && user->operands.size() > 1)
                start = user->operands[0].value.reg;
            else if (user->operation == LiftedOperation::SETLIST && user->operands.size() > 2)
                start = user->operands[1].value.reg;
            const auto implicit = start >= 0 ? function.implicitUses.find(user) : function.implicitUses.end();
            const bool consumed =
                start >= 0 && implicit != function.implicitUses.end() && ref.regIndex >= start &&
                static_cast<size_t>(ref.regIndex - start) < implicit->second.size() &&
                implicit->second[static_cast<size_t>(ref.regIndex - start)] == ref.version;
            const bool produced = consumed && std::ranges::any_of(producers, [&](const Producer &producer) {
                return producer.base <= ref.regIndex && dominates(producer, user);
            });
            if (!produced)
                throw Fission::DecompilerError(std::format("malformed bytecode: instruction {} reads R{} before any write", user->instructionIndex, ref.regIndex));
        }
    }
}

// single-use value whose one user is a call-family op consuming it as a non-callee arg.
// gates inlining a closure into the call site (`foo(function() ... end)`).
// A value only a numeric for reads sits in that loop's hidden bound register; it is never a write to an older local.
bool ASTLifter::OnlyBoundsNumericFor(const LiftedOperand &target) {
    const auto &func = *m_currentFunction;
    if (target.type != LiftedOperandType::Register || target.value.reg < func.lpLiftedFunction->lpDeserialized->numparams)
        return false;
    const auto users = func.users.find({target.value.reg, target.ssaVersion});
    if (users == func.users.end() || users->second.empty())
        return false;
    return std::ranges::all_of(users->second, [&](const LiftedInstruction *user) {
        if (user->operation == LiftedOperation::FORNPREP || user->operation == LiftedOperation::FORNLOOP)
            return true;
        if (user->operation != LiftedOperation::PHI)
            return false;
        // the prep block also merges loop-carried locals; only its own limit/step/index registers are bounds
        const int32_t owner = DefinitionBlock(user);
        if (owner < 0 || static_cast<size_t>(owner) >= func.basicBlocks.size())
            return false;
        const auto *prep = func.basicBlocks[owner].lpTail;
        if (!prep || prep->operation != LiftedOperation::FORNPREP || prep->operands.empty())
            return false;
        const int32_t base = prep->operands[0].value.reg;
        return user->operands[0].value.reg >= base && user->operands[0].value.reg <= base + 2;
    });
}

static bool IsSingleUseCallArgument(AnalyzedFunction *func, int32_t reg, int32_t ssaVersion) {
    SSARef ref{static_cast<uint8_t>(reg), ssaVersion};
    auto it = func->users.find(ref);
    if (it == func->users.end() || it->second.size() != 1)
        return false;
    auto *user = it->second.front();
    if (!user || user->operands.empty() || func->GetBlockId(user) < 0)
        return false;
    // a call rebuilt from an inlined body copies its arguments into place
    const auto &rebuilt = func->lpLiftedFunction->recoveredCallAt;
    if (const auto at = static_cast<size_t>(user->instructionIndex);
        user->operation == LiftedOperation::MOVE && at < rebuilt.size() && rebuilt[at] >= 0)
        return IsSingleUseCallArgument(func, user->operands[0].value.reg, user->operands[0].ssaVersion);
    switch (user->operation) {
    case LiftedOperation::CALL:
    case LiftedOperation::CALLFB:
    case LiftedOperation::NAMECALL:
        break;
    default:
        return false;
    }
    const int32_t calleeReg = user->operands[0].value.reg;
    // closure being the callee itself is an IIFE, not a passed-arg.
    if (reg == calleeReg)
        return false;
    // NAMECALL's auto-bound `self` at calleeReg+1 isn't a user-visible arg.
    if (user->operation == LiftedOperation::NAMECALL && reg == calleeReg + 1)
        return false;
    return true;
}

// single-use value whose one user is a NEWCLASSMEMBER consuming it as the member value (operand[1]).
// gates inlining a class method's closure straight into the class body (`function m(self) ... end`).
static bool IsSingleUseClassMemberValue(AnalyzedFunction *func, int32_t reg, int32_t ssaVersion) {
    SSARef ref{static_cast<uint8_t>(reg), ssaVersion};
    auto it = func->users.find(ref);
    if (it == func->users.end() || it->second.size() != 1)
        return false;
    auto *user = it->second.front();
    return user && user->operation == LiftedOperation::NEWCLASSMEMBER && user->operands.size() >= 2 && user->operands[1].value.reg == reg;
}

// the one version a loop-header phi carries in from outside the loop, or -1 when entry edges merge distinct values
static int32_t SoleEntryVersion(const BasicBlock &header, const LiftedInstruction &phi) {
    int32_t entry = -1;
    for (size_t i = 0; i < header.predecessors.size() && i + 1 < phi.operands.size(); ++i) {
        if (header.loopLatch.has_value() && header.predecessors[i] == header.loopLatch.value())
            continue;
        const int32_t version = phi.operands[i + 1].ssaVersion;
        if (entry >= 0 && entry != version)
            return -1;
        entry = version;
    }
    return entry;
}

// valid Luau ident (alnum + _, no leading digit, not a keyword). Roblox instance names may have
// spaces; reject those.
static bool IsValidLuauIdent(const std::string &s) { return Fission::IsValidLuauIdentifier(s); }

static bool NamesStringConstant(const DeserializedFunction &proto, const std::string &name) {
    for (const auto &constant : proto.constants)
        if (const auto *text = std::get_if<LuauString>(&constant.constantData); text && *text == name)
            return true;
    for (const auto *child : proto.subfunctions)
        if (child && NamesStringConstant(*child, name))
            return true;
    return false;
}

// Whether `name` means something else where the child is made than the variable it goes into.
static bool TakenByAnother(const AnalyzedFunction &parent, const AnalyzedFunction &child, const LiftedOperand &destination, const std::string &name) {
    if (!child.enclosingNames.contains(name))
        return false;
    auto around = child.enclosingNames;
    const auto own = static_cast<uint8_t>(destination.value.reg);
    around.versions = nullptr;
    // an earlier variable of its own register is closed once this one opens
    around.overrides = nullptr;
    return around.contains(name) ||
           std::ranges::any_of(parent.ssaOverrides, [&](const auto &entry) { return entry.second == name && entry.first.regIndex != own; }) ||
           std::ranges::any_of(parent.variableNames, [&](const auto &entry) {
               return entry.second == name && entry.first.regIndex != own && child.enclosingNames.defined.test(entry.first.regIndex);
           });
}

// The name chosen for the recorded local a closure opens: it is apart from the names around it already, and the local's later values go
// by it.
static std::optional<std::string> OpenedLocalName(const AnalyzedFunction &parent, const LiftedOperand &destination) {
    const auto *made = parent.GetDefinition(destination);
    const auto &code = parent.lpLiftedFunction->instructions;
    if (made)
        for (const auto &local : parent.lpLiftedFunction->lpDeserialized->locvars)
            if (local.reg == destination.value.reg && local.startpc > made->instructionIndex && static_cast<size_t>(local.startpc) <= code.size())
                if (const auto chosen = parent.debugLocalNames.find({local.reg, local.startpc});
                    chosen != parent.debugLocalNames.end() &&
                    std::all_of(code.begin() + made->instructionIndex + 1, code.begin() + local.startpc, [](const LiftedInstruction &between) {
                        return between.operation == LiftedOperation::CAPTURE || between.operation == LiftedOperation::NOP;
                    }))
                    return chosen->second;
    return std::nullopt;
}

std::string ASTLifter::ClosureName(const LiftedOperand &destination, const DeserializedFunction &proto, const AnalyzedFunction &child) {
    // `local function g` beside another local g goes by the name chosen for its own, or by that of its copy: `local h = g; local g = x`
    if (const auto own = m_currentFunction->variableNames.find({static_cast<uint8_t>(destination.value.reg), destination.ssaVersion});
        proto.debugName && own != m_currentFunction->variableNames.end() && own->second != *proto.debugName) {
        bool recorded = false, beside = false;
        for (const auto &local : m_currentFunction->lpLiftedFunction->lpDeserialized->locvars)
            if (const auto chosen = m_currentFunction->debugLocalNames.find({local.reg, local.startpc}); chosen == m_currentFunction->debugLocalNames.end())
                continue;
            else if (local.reg != destination.value.reg)
                beside |= chosen->second == *proto.debugName;
            else if (chosen->second == own->second) {
                recorded = true;
                beside |= local.varname == *proto.debugName;
            }
        if (recorded && beside)
            return own->second;
    }
    if (!proto.debugName && !m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty())
        if (const auto local = m_currentFunction->variableNames.find({static_cast<uint8_t>(destination.value.reg), destination.ssaVersion});
            local != m_currentFunction->variableNames.end() &&
            (OpenedLocalName(*m_currentFunction, destination) == local->second ||
             (!TakenByAnother(*m_currentFunction, child, destination, local->second) && !m_globalNames.contains(local->second))))
            return local->second;
    return GetFunctionName(&proto);
}

// Whether a merge joins the value, or what in-place updates of its register (`f *= x`) make of it: they carry the same local on.
static bool FeedsMerge(const AnalyzedFunction &function, const LiftedOperand &value) {
    std::vector<LiftedOperand> pending{value};
    boost::unordered_flat_set<int32_t> seen{value.ssaVersion};
    while (!pending.empty()) {
        const LiftedOperand current = pending.back();
        pending.pop_back();
        if (function.IsConsumedByPhi(current))
            return true;
        const auto users = function.users.find({static_cast<uint8_t>(current.value.reg), current.ssaVersion});
        if (users == function.users.end())
            continue;
        for (const auto *user : users->second)
            if (user->operation != LiftedOperation::PHI && !user->operands.empty() && user->operands[0].type == LiftedOperandType::Register &&
                user->operands[0].value.reg == current.value.reg && SSABuilder::GetRegisterAccess(*user, 0) == AccessType::Write &&
                seen.insert(user->operands[0].ssaVersion).second)
                pending.push_back(user->operands[0]);
    }
    return false;
}

static std::string DisambiguateClosureName(
    AnalyzedFunction &parent, const AnalyzedFunction &child, const std::unordered_set<std::string> &globalNames, const LiftedOperand &destination,
    int32_t bytecodeId, bool createsBinding, std::string name
) {
    const auto occupied = [&](const std::string &candidate) {
        return globalNames.contains(candidate) || TakenByAnother(parent, child, destination, candidate);
    };
    // A name a global also spells captures that global's reads in the emitted source wherever the local
    // is spelt, so it must be disambiguated even when the destination register keeps an earlier binding
    // (a reused register, not a fresh local). Only an upper-scope name needs this write to open a
    // binding: otherwise the emitted name still refers to that scope's variable, not a new local.
    const bool shadowsGlobal = globalNames.contains(name);
    const auto opened = OpenedLocalName(parent, destination);
    if (opened == name)
        return name;
    if (!occupied(name) || (!shadowsGlobal && !createsBinding) || FeedsMerge(parent, destination))
        return name;

    // a register written further down can have such a name already
    const auto given = [&](const std::string &candidate) {
        const auto other = [&](const auto &entry) { return entry.second == candidate && entry.first.regIndex != destination.value.reg; };
        return std::ranges::any_of(parent.ssaOverrides, other) || std::ranges::any_of(parent.variableNames, other);
    };
    const std::string base = std::format("{}_{}", name, bytecodeId);
    std::string unique = opened && !occupied(*opened) ? *opened : base;
    for (size_t index = 2; occupied(unique) || (unique != opened && given(unique)); ++index)
        unique = std::format("{}_{}", base, index);
    parent.ssaOverrides.Set({static_cast<uint8_t>(destination.value.reg), destination.ssaVersion}, unique);
    return unique;
}

// notes that one by-reference captured cell holds both values in turn
void ASTLifter::JoinCell(const SSARef &value, const SSARef &other) {
    const auto cellOf = [&](const SSARef &ref) {
        const auto [found, fresh] = m_cellOf.try_emplace(ref, static_cast<int32_t>(m_capturedCells.size()));
        if (fresh)
            m_capturedCells.push_back({ref});
        return found->second;
    };
    const int32_t cell = cellOf(value), joined = cellOf(other);
    if (cell == joined)
        return;
    for (const auto &ref : m_capturedCells[joined]) {
        m_cellOf[ref] = cell;
        m_capturedCells[cell].push_back(ref);
    }
    m_capturedCells[joined].clear();
}

bool ASTLifter::CellOutlivesScope(const SSARef &opening, int32_t here) {
    const auto cell = m_cellOf.find(opening);
    return here >= 0 && cell != m_cellOf.end() && std::ranges::any_of(m_capturedCells[cell->second], [&](const SSARef &value) {
               const auto *write = m_capturedVariableWrites.contains(value)
                                       ? m_currentFunction->GetDefinition({LiftedOperandType::Register, {value.regIndex}, value.version})
                                       : nullptr;
               const int32_t there = write ? BlockOf(write) : -1;
               return there >= 0 && there != here && (!BlockDominates(here, there) || !std::ranges::includes(m_loopsOfBlock[there], m_loopsOfBlock[here]));
           });
}

// the values a closure shares with `opening` through one cell follow its name
void ASTLifter::RenameCell(const SSARef &opening, const std::string &from, const std::string &to) {
    const auto cell = m_cellOf.find(opening);
    if (cell == m_cellOf.end())
        return;
    for (const auto &value : m_capturedCells[cell->second])
        if (const auto name = m_currentFunction->ssaOverrides.find(value); name != m_currentFunction->ssaOverrides.end() && name->second == from)
            m_currentFunction->ssaOverrides.Set(value, to);
}

// two variables in different registers that live at one time go by different names, whichever rule gave them theirs
void ASTLifter::KeepNamesApart(AnalyzedFunction &function) {
    struct Life {
        uint8_t reg = 0;
        int32_t from = (std::numeric_limits<int32_t>::max)(), until = -1;
    };
    const int32_t parameters = function.lpLiftedFunction->lpDeserialized->numparams;
    const auto given = [&](const SSARef &ref) -> const std::string * {
        if (const auto name = function.ssaOverrides.find(ref); name != function.ssaOverrides.end())
            return &name->second;
        const auto name = function.variableNames.find(ref);
        return name == function.variableNames.end() ? nullptr : &name->second;
    };
    std::map<std::string, std::set<std::pair<uint8_t, int32_t>>> variables;
    const auto name = [&](const SSARef &ref, const std::string &spelled) {
        const SSARef variable = VariableOf(ref);
        variables[spelled].emplace(variable.regIndex, variable.version);
    };
    for (const auto &[ref, definition] : function.definitionMap)
        if (const auto *spelled = given(ref))
            name(ref, *spelled);
    for (int32_t reg = 0; reg < parameters; ++reg)
        name({static_cast<uint8_t>(reg), 0}, function.GetVarName(reg, 0));
    boost::unordered_flat_map<SSARef, Life, std::hash<SSARef>> lives;
    for (const auto &[spelled, holders] : variables)
        if (holders.begin()->first != holders.rbegin()->first)
            for (const auto &[reg, version] : holders)
                lives.try_emplace({reg, version}, Life{.reg = reg});
    if (lives.empty())
        return;
    const auto live = [&](const SSARef &ref, const int32_t from) {
        const auto life = lives.find(VariableOf(ref));
        if (life == lives.end())
            return;
        life->second.from = (std::min)(life->second.from, from);
        if (const auto users = function.users.find(ref); users != function.users.end())
            for (const LiftedInstruction *user : users->second)
                if (user->operation != LiftedOperation::PHI)
                    life->second.until = (std::max)(life->second.until, EvaluatedBy(*user));
    };
    for (const auto &[ref, definition] : function.definitionMap)
        if (definition)
            live(ref, definition->operation == LiftedOperation::PHI ? (std::numeric_limits<int32_t>::max)() : definition->instructionIndex);
    for (int32_t reg = 0; reg < parameters; ++reg)
        live({static_cast<uint8_t>(reg), 0}, -1);
    const auto taken = [&](const std::string &name) {
        const auto names = [&](const auto &entry) { return entry.second == name; };
        return variables.contains(name) || m_globalNames.contains(name) || function.enclosingNames.contains(name) ||
               std::ranges::any_of(function.upvalueNames, names) || std::ranges::any_of(function.upvalueNameOverrides, names);
    };
    std::vector<std::tuple<std::string, uint8_t, std::string>> renames;
    for (const auto &[name, holders] : variables) {
        if (holders.begin()->first == holders.rbegin()->first)
            continue;
        std::vector<Life> open;
        for (const auto &[reg, version] : holders)
            open.push_back(lives[{reg, version}]);
        std::ranges::sort(open, {}, &Life::from);
        std::set<uint8_t> apart;
        std::map<uint8_t, int32_t> until;
        for (const Life &life : open) {
            if (apart.contains(life.reg))
                continue;
            for (const auto &[reg, last] : until)
                if (reg != life.reg && life.from < last && !apart.contains(reg) && (std::max)(reg, life.reg) >= parameters)
                    apart.insert(life.reg >= parameters ? life.reg : reg);
            auto &last = until[life.reg];
            last = (std::max)(last, life.until);
        }
        int number = 1;
        for (const uint8_t reg : apart) {
            std::string other;
            do
                other = std::format("{}_{}", name, ++number);
            while (taken(other));
            renames.emplace_back(name, reg, other);
        }
    }
    for (const auto &[old, reg, other] : renames) {
        std::vector<SSARef> values;
        for (const auto &[ref, definition] : function.definitionMap)
            if (const auto *spelled = ref.regIndex == reg ? given(ref) : nullptr; spelled && *spelled == old)
                values.push_back(ref);
        for (const SSARef &ref : values)
            if (function.ssaOverrides.contains(ref))
                function.ssaOverrides.Set(ref, other);
            else
                function.SetVariableName(ref.regIndex, ref.version, other);
        for (auto &[local, chosen] : function.debugLocalNames)
            if (local.first == reg && chosen == old)
                chosen = other;
    }
}

// a value read past the innermost loop holding its write outlives one iteration's `local`
static bool ReadAfterEnclosingLoop(const AnalyzedFunction &function, const LiftedInstruction &definition, const LiftedOperand &output) {
    const int32_t at = definition.instructionIndex;
    std::optional<std::pair<int32_t, int32_t>> loop;
    for (const auto &header : function.basicBlocks) {
        if (header.bType != BlockType::LoopHeader || !header.loopLatch || *header.loopLatch >= function.basicBlocks.size() || !header.lpHead)
            continue;
        const auto *latchTail = function.basicBlocks[*header.loopLatch].lpTail;
        if (!latchTail)
            continue;
        const int32_t from = header.lpHead->instructionIndex, to = latchTail->instructionIndex;
        if (from <= at && at <= to && (!loop || to - from < loop->second - loop->first))
            loop.emplace(from, to);
    }
    if (!loop)
        return false;
    const auto users = function.users.find({static_cast<uint8_t>(output.value.reg), output.ssaVersion});
    return users != function.users.end() && std::ranges::any_of(users->second, [&](const LiftedInstruction *user) {
               return user->operation != LiftedOperation::PHI && (user->instructionIndex < loop->first || user->instructionIndex > loop->second);
           });
}

std::shared_ptr<Expression> ASTLifter::InvertCondition(const std::shared_ptr<Expression> &cond) {
    if (auto unary = NodeCast<UnaryExpressionNode>(cond); unary && unary->op == "not ")
        return Fission::Conditions::OnLinesOf(cond, unary->operand);

    if (auto binary = NodeCast<BinaryExpressionNode>(cond)) {
        // `==` / `~=` are exact negations of each other with the same operands, so flipping is sound.
        if (binary->op == "==") {
            binary->op = "~=";
            return binary;
        } else if (binary->op == "~=") {
            binary->op = "==";
            return binary;
        }
        // Relational operators are NOT algebraically invertible here: `a < b` and `a >= b` differ on
        // NaN (`not (nan < x)` is true, `nan >= x` is false) and, when the compare raises on mismatched
        // types, `a >= b` fires a different error than `not (a < b)`; the operator and operand order in
        // the "attempt to compare" message change. `a > b` also lowers to `b < a` in bytecode, so
        // flipping to `<=` swaps which operand is evaluated first. The only faithful inversion keeps the
        // exact comparison and negates it. (`not (a < b)` recompiles to the same LT with an inverted
        // branch, preserving operand order and the raised error.)
    }

    return Fission::Conditions::OnLinesOf(cond, Fission::MakeShared<UnaryExpressionNode>("not ", cond));
}

ASTLifter::ASTLifter() {}

bool ASTLifter::RegisterHeldOtherVariable(const LiftedInstruction &inst, const LiftedOperand &target) {
    const int block = BlockOf(&inst);
    if (block < 0 || target.type != LiftedOperandType::Register)
        return false;
    for (const auto *previous = &inst - 1; previous >= m_currentFunction->basicBlocks[block].lpHead; --previous)
        if (const auto defs = m_defsByInstruction.find(previous); defs != m_defsByInstruction.end())
            for (const auto &ref : defs->second)
                if (ref.regIndex == target.value.reg)
                    return ResolveVariableName({LiftedOperandType::Register, {ref.regIndex}, ref.version}, false) != ResolveVariableName(target, false);
    const auto write = ClassifyRegisterWrite(inst);
    return (!write.defined && write.fresh) || DeclaresLocal(inst, target);
}

// The debug name of a loop variable bound right after its `for` prep instruction.
std::optional<std::string> ASTLifter::LoopDebugName(int32_t reg, int32_t prepIndex) const {
    // a move-elided inline parameter of the body's first call opens on the same register and pc; the loop variable outlives it
    const LuauLocalVar *found = nullptr;
    for (const auto &local : m_currentFunction->lpLiftedFunction->lpDeserialized->locvars)
        if (local.reg == reg && local.startpc == prepIndex + 1 && IsValidLuauIdent(local.varname) && !m_globalNames.contains(local.varname) &&
            (!found || local.endpc > found->endpc))
            found = &local;
    if (!found)
        return std::nullopt;
    if (const auto chosen = m_currentFunction->debugLocalNames.find({found->reg, found->startpc}); chosen != m_currentFunction->debugLocalNames.end())
        return chosen->second;
    return m_currentFunction->DebugLocalName(found->varname);
}

// A class name is hoisted: the compiler nils its register at block start and `NEWCLASS` fills it; both versions are the class.
static std::optional<std::string> HoistedClassName(const AnalyzedFunction &function, const SSARef &ref) {
    const auto found = function.definitionMap.find(ref);
    if (found == function.definitionMap.end() || !found->second)
        return std::nullopt;
    const LiftedInstruction *definition = found->second;
    const auto &instructions = function.lpLiftedFunction->instructions;
    if (definition->operation == LiftedOperation::LOAD && definition->operands.size() > 1 && definition->operands[1].type == LiftedOperandType::ImmediateNil) {
        // only closures read the hoisted nil; a direct read is another local that held the register first
        if (const auto users = function.users.find(ref);
            users != function.users.end() && std::ranges::any_of(users->second, [](const LiftedInstruction *user) { return user->operation != LiftedOperation::CAPTURE; }))
            return std::nullopt;
        for (size_t index = static_cast<size_t>(definition->instructionIndex) + 1; index < instructions.size(); ++index)
            if (instructions[index].operation == LiftedOperation::NEWCLASS && !instructions[index].operands.empty() &&
                instructions[index].operands[0].value.reg == ref.regIndex) {
                definition = &instructions[index];
                break;
            }
    }
    if (definition->operation != LiftedOperation::NEWCLASS || definition->operands.size() < 4)
        return std::nullopt;
    const auto &constants = function.lpLiftedFunction->lpDeserialized->constants;
    const auto index = static_cast<size_t>(definition->operands[3].value.imm.k);
    if (index >= constants.size() || !constants[index].IsClassShape())
        return std::nullopt;
    const auto &name = std::get<LuauClassShape>(constants[index].constantData).className;
    return name.empty() ? std::nullopt : std::optional(name);
}

// Finds whether this function's own statements (not nested closures) declare and/or assign `name`.
static void ScanBinding(const std::vector<std::shared_ptr<Statement>> &statements, const std::string &name, bool &declared, bool &assigned) {
    const auto named = [&](const std::shared_ptr<Expression> &expression) {
        const auto identifier = NodeCast<IdentifierExpressionNode>(expression);
        return identifier && identifier->identifier && identifier->identifier->name == name;
    };
    const auto scanRets = [&](const std::vector<std::shared_ptr<Expression>> &rets, bool isDeclaration) {
        if (std::ranges::any_of(rets, named))
            (isDeclaration ? declared : assigned) = true;
    };
    for (const auto &statement : statements) {
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
            declared |= named(declaration->identifier);
        } else if (const auto function = NodeCast<FunctionDeclarationNode>(statement)) {
            if (function->functionName == name)
                (function->bIsLocalDeclaration ? declared : assigned) = true;
        } else if (const auto assignment = NodeCast<AssignmentStatementNode>(statement)) {
            assigned |= named(assignment->left);
        } else if (const auto expression = NodeCast<ExpressionStatementNode>(statement)) {
            if (const auto call = NodeCast<CallExpressionNode>(expression->expression))
                scanRets(call->rets, call->bIsLocalDeclaration);
            else if (const auto nameCall = NodeCast<NameCallExpressionNode>(expression->expression))
                scanRets(nameCall->rets, nameCall->bIsLocalDeclaration);
        } else if (const auto numeric = NodeCast<ForNumericNode>(statement)) {
            declared |= named(numeric->loopVariable);
        } else if (const auto generic = NodeCast<ForGeneralNode>(statement)) {
            declared |= std::ranges::any_of(generic->loopVariables, named);
        }
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { ScanBinding(body, name, declared, assigned); });
    }
}

// Stamps statements appended during its lifetime with the instruction they were lifted for.
struct OriginStamp {
    std::vector<std::shared_ptr<Statement>> &statements;
    size_t from;
    int32_t pc;
    ~OriginStamp() {
        for (size_t i = from; i < statements.size(); ++i)
            if (statements[i] && statements[i]->originPc < 0)
                statements[i]->originPc = pc;
    }
};

struct PendingChildLift {
    AnalyzedFunction *function;
    // what the closure's site gave the function; other sites of it give their own before this one is lifted
    AnalyzedFunction::GivenNames given;
    std::shared_ptr<BlockStatementNode> body;
    FissionDebugNotes *debugNotes;
    std::shared_ptr<const InlineSourceMap> inlineSources;
    std::vector<std::pair<int32_t, std::shared_ptr<Identifier>>> params;
    std::shared_ptr<Statement> prologue = nullptr;
    bool keepUnreadLocals = true;
    bool shuffled = false;
    bool ownsBox = false;
};
static thread_local std::vector<PendingChildLift> *t_pendingChildLifts = nullptr;
// Set only for the retry after closures unfolded into too many copies: sharing closure bodies rewrites every
// emission, so ordinary programs keep the normal path.
static thread_local bool t_forcedLambdaLift = false;
static thread_local bool t_containsLiftFailures = false;
static thread_local size_t t_containedLiftFailures = 0;
// Register-named captures made authoritative: their declaration is rewritten to a one-element table
// and every later read becomes a member access, so a hoisted forwarder can share the cell without a
// shadowing write-back.
static thread_local std::unordered_set<std::string> t_authoritativeBoxNames;
// how many closure bodies one chunk may be written out into
static thread_local size_t t_closureCopies = 0;

// Captures are passed to the lifted body in a table so that writes inside the body reach the caller's
// variable: every reference to a captured name becomes __box[k]. Registered per deferred body and
// applied right after that body is filled.
static thread_local std::unordered_map<BlockStatementNode *, std::vector<std::string>> t_lambdaBoxRewrite;
// Names boxed by the body currently being lifted; a nested site whose captures match passes the same
// table through instead of copying it, so every level shares one cell.
static thread_local std::vector<std::string> t_currentBoxNames;
// Forwarders generated by the lift; the body rewrite must not rewrite inside them (their capture
// references are already resolved for the scope they are emitted in).
static thread_local std::unordered_set<BlockStatementNode *> t_generatedForwarders;

static std::shared_ptr<Expression> BoxMember(int32_t index) {
    auto member = Fission::MakeShared<MemberExpressionNode>(Fission::MakeShared<NumberLiteralNode>(index));
    member->table = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>("__box"));
    return member;
}

// Puts `stands(name)`, where it gives something, in place of every read and assignment of a name below `statements`; `enters` tells
// which function bodies to go through.
template <typename Stands, typename Enters>
static void ReplaceNames(const std::vector<std::shared_ptr<Statement>> &statements, Stands &&stands, Enters &&enters) {
    std::vector<std::shared_ptr<Statement>> pending(statements.begin(), statements.end());
    std::vector<std::shared_ptr<Expression> *> slots;
    const auto queue = [&](std::shared_ptr<Expression> &slot) {
        if (const auto function = NodeCast<FunctionDeclarationNode>(slot)) {
            if (function->lpFunctionBody && enters(*function))
                pending.insert(pending.end(), function->lpFunctionBody->body.begin(), function->lpFunctionBody->body.end());
        } else {
            slots.push_back(&slot);
        }
    };
    const auto operands = [&](const std::shared_ptr<Expression> &expression) {
        const auto call = NodeCast<CallExpressionNode>(expression);
        const auto method = NodeCast<NameCallExpressionNode>(expression);
        if (!(call && call->bIsLocalDeclaration) && !(method && method->bIsLocalDeclaration))
            return ForEachSubExpression(expression, queue);
        // its results are declared here
        queue(call ? call->callee : method->calledOn);
        std::ranges::for_each(call ? call->arguments : method->arguments, queue);
    };
    while (!pending.empty()) {
        const auto statement = std::move(pending.back());
        pending.pop_back();
        if (!statement)
            continue;
        if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
            if (declaration->value)
                queue(declaration->value);
            std::ranges::for_each(declaration->extraValues, queue);
        } else if (auto expression = AsExpression(statement)) {
            if (NodeCast<FunctionDeclarationNode>(expression))
                queue(expression);
            else
                operands(expression);
        } else {
            ForEachStatementExpression(statement, queue);
        }
        ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &body) { pending.insert(pending.end(), body.begin(), body.end()); });
        while (!slots.empty()) {
            auto &slot = *slots.back();
            slots.pop_back();
            if (const auto name = NodeCast<IdentifierExpressionNode>(slot); name && name->identifier) {
                if (auto standing = stands(name->identifier->name))
                    slot = std::move(standing);
            } else if (slot) {
                operands(slot);
            }
        }
    }
}

static std::shared_ptr<Expression> BoxedNameMember(const std::string &name) {
    auto member = Fission::MakeShared<MemberExpressionNode>(Fission::MakeShared<NumberLiteralNode>(1));
    member->table = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(name));
    return member;
}

// Rewrites every declaration of `name` in the tree into a one-element table and turns the reads that
// follow it in the same block into `name[1]`. Returns false when the name has no declaration, which
// means the transform cannot be proven and the decompilation must keep its refusal.
static bool BoxCapturedLocalInBlock(std::vector<std::shared_ptr<Statement>> &body, const std::string &name) {
    for (size_t i = 0; i < body.size(); ++i) {
        if (const auto declaration = NodeCast<VariableDeclarationNode>(body[i]); declaration && declaration->identifier) {
            const auto id = NodeCast<IdentifierExpressionNode>(declaration->identifier);
            if (id && id->identifier && id->identifier->name == name) {
                if (!declaration->value)
                    return false;
                declaration->value = Fission::MakeShared<TableLiteralNode>(std::vector<std::shared_ptr<Expression>>{declaration->value});
                ReplaceNames(
                    {body.begin() + static_cast<std::ptrdiff_t>(i) + 1, body.end()},
                    [&](const std::string &read) { return read == name ? BoxedNameMember(name) : nullptr; },
                    [](const FunctionDeclarationNode &function) { return !t_generatedForwarders.contains(function.lpFunctionBody.get()); }
                );
                return true;
            }
        }
    }
    for (auto &statement : body) {
        bool found = false;
        ForEachChildBlock(statement, [&](std::vector<std::shared_ptr<Statement>> &child) {
            if (!found)
                found = BoxCapturedLocalInBlock(child, name);
        });
        if (found)
            return true;
    }
    return false;
}

// a block several paths run cannot be written out on each of them
struct SharedBlockError : Fission::DecompilerError {
    // the one to give a single way in first
    std::vector<uint32_t> blocks;
    SharedBlockError(std::vector<uint32_t> ids, const std::string &message) : DecompilerError(message), blocks(std::move(ids)) {}
};

// forgets the closures a lift that did not finish left to be lifted
static void DropPendingChildLifts(size_t from) {
    auto &pending = *t_pendingChildLifts;
    for (size_t index = from; index < pending.size(); ++index) {
        const auto *body = pending[index].body.get();
        g_pendingClones->unfilled.erase(body);
        g_pendingClones->mirrors.erase(body);
    }
    pending.erase(pending.begin() + static_cast<std::ptrdiff_t>(from), pending.end());
}

static void RebuildSSA(AnalyzedFunction &function) {
    function.definitionMap.clear();
    function.implicitUses.clear();
    function.useCounts.clear();
    function.users.clear();
    function.phiConsumed.reset();
    function.m_definitionIndexed = 0;
    auto inner = std::move(function.innerFunctions);
    function.innerFunctions.clear();
    SSABuilder{}.Build(function);
    function.innerFunctions = std::move(inner);
}

// Lifts a function. A block the lift can neither place once nor copy to every path is given one way in, and the function lifted again.
static ASTFunction LiftRouted(ASTLifter &lifter, AnalyzedFunction &function) {
    constexpr int kMaxRoutes = 192;
    const size_t waiting = t_pendingChildLifts->size();
    if (int left = Fission::g_routesForced) {
        const auto count = static_cast<uint32_t>(function.basicBlocks.size());
        for (uint32_t block = 0; left > 0 && block < count; ++block)
            if (function.basicBlocks[block].bType != BlockType::Dead && ControlFlowAnalyzer{}.RouteThroughSelector(function, block))
                --left;
        RebuildSSA(function);
    }
    for (int route = 0;; ++route) {
        try {
            return lifter.LiftBody(function);
        } catch (const SharedBlockError &error) {
            if (t_forcedLambdaLift || route == kMaxRoutes ||
                std::ranges::none_of(error.blocks, [&](uint32_t block) { return ControlFlowAnalyzer{}.RouteThroughSelector(function, block); }))
                throw;
        }
        DropPendingChildLifts(waiting);
        RebuildSSA(function);
    }
}

static std::vector<std::shared_ptr<Statement>> LiftChildBody(ASTLifter &child, AnalyzedFunction &function) {
    try {
        return LiftRouted(child, function).statements;
    } catch (const Fission::TimeBudgetError &) {
        throw;
    } catch (const Fission::DecompilerError &error) {
        if (!t_containsLiftFailures)
            throw;
        ++t_containedLiftFailures;
        std::vector<std::shared_ptr<Expression>> reason{
            Fission::MakeShared<StringLiteralNode>(std::format("Fission could not decompile this function: {}", error.what()))
        };
        auto callee = Fission::MakeShared<IdentifierExpressionNode>(GlobalIdentifier("error"));
        return {Fission::MakeShared<CallExpressionNode>(std::move(callee), std::move(reason), std::vector<std::shared_ptr<Expression>>{}, false, false)};
    }
}

static void RunPendingChildLift(size_t index) {
    auto &pending = *t_pendingChildLifts;
    const PendingChildLift item = std::move(pending[index]); // the lift below can grow `pending`
    if (item.function->givenAt != static_cast<int64_t>(index))
        item.function->Give(item.given);
    item.function->givenAt = -1;
    ASTLifter child;
    child.SetDebugNotes(item.debugNotes);
    child.SetInlineSources(item.inlineSources);
    child.SetKeepUnreadLocals(item.keepUnreadLocals);
    const auto rewrite = t_lambdaBoxRewrite.find(item.body.get());
    struct BoxNameScope {
        std::vector<std::string> previous;
        ~BoxNameScope() { t_currentBoxNames = std::move(previous); }
    } boxNameScope{t_currentBoxNames};
    if (rewrite != t_lambdaBoxRewrite.end() && item.ownsBox)
        t_currentBoxNames = rewrite->second;
    item.body->body = LiftChildBody(child, *item.function);
    item.body->bHoldsNoFunction = std::ranges::none_of(item.function->lpLiftedFunction->instructions, [](const LiftedInstruction &instruction) {
        return instruction.operation == LiftedOperation::NEWCLOSURE || instruction.operation == LiftedOperation::DUPCLOSURE;
    });
    pending[index].shuffled = child.HadShuffledRegisters();
    if (item.prologue)
        item.body->body.insert(item.body->body.begin(), item.prologue);
    if (rewrite != t_lambdaBoxRewrite.end()) {
        const auto names = std::move(rewrite->second);
        t_lambdaBoxRewrite.erase(rewrite);
        ReplaceNames(
            item.body->body,
            [&](const std::string &read) {
                const auto boxed = std::ranges::find(names, read);
                return boxed == names.end() ? nullptr : BoxMember(static_cast<int32_t>(boxed - names.begin()) + 1);
            },
            [&](const FunctionDeclarationNode &function) {
                // a body still to be lifted takes the names along
                if (!g_pendingClones->unfilled.contains(function.lpFunctionBody.get()))
                    return true;
                t_lambdaBoxRewrite.try_emplace(function.lpFunctionBody.get(), names);
                return false;
            }
        );
    }
    for (const auto &[paramIndex, name] : item.params) {
        name->name = item.function->GetVarName(paramIndex, 0);
        if (name->name.empty() || name->name == std::format("v{}", paramIndex))
            name->name = std::format("a{}", paramIndex);
    }
    // a clone of this body taken before it was filled is filled from it; those clones may in turn have clones
    auto &clones = *g_pendingClones;
    std::vector<std::shared_ptr<BlockStatementNode>> filled{item.body};
    clones.unfilled.erase(item.body.get());
    while (!filled.empty()) {
        const auto source = std::move(filled.back());
        filled.pop_back();
        auto [first, last] = clones.mirrors.equal_range(source.get());
        std::vector<std::shared_ptr<BlockStatementNode>> mirrored;
        for (auto it = first; it != last; ++it)
            mirrored.push_back(it->second);
        clones.mirrors.erase(first, last);
        for (auto &mirror : mirrored) {
            mirror->body.clear();
            mirror->bHoldsNoFunction = source->bHoldsNoFunction;
            for (const auto &statement : source->body)
                mirror->body.push_back(CloneStatement(statement));
            clones.unfilled.erase(mirror.get());
            filled.push_back(std::move(mirror));
        }
    }
}

// Names a closure's function afresh for one of its sites.
void ASTLifter::PrepareChild(AnalyzedFunction &target) {
    target.givenAt = -1;
    target.PopulateNames(); // populate to prevent bad usages.
    SeedEnclosingNames(target);
    // disambiguate this nested fn's own vN/argN from the upvalues it captures.
    target.nameSuffix = std::format("_{}", target.lpLiftedFunction->lpDeserialized->bytecodeId);
}

const std::vector<SSARef> &ASTLifter::UserRefsOfRegister(uint8_t reg) {
    const auto &users = m_currentFunction->users;
    if (m_userRefsFunction != m_currentFunction || m_userRefsIndexed != users.size()) {
        m_userRefsByRegister.clear();
        m_userSpans.clear();
        m_olderValues.clear();
        for (const auto &[ref, _] : users)
            m_userRefsByRegister[ref.regIndex].push_back(ref);
        // a value nothing reads still held a local, so a later write may be the next local in its register
        for (const auto &[ref, definition] : m_currentFunction->definitionMap)
            if (m_keepUnreadLocals && definition && definition->operation != LiftedOperation::PHI && ref.version > 0 && !users.contains(ref))
                m_userRefsByRegister[ref.regIndex].push_back(ref);
        m_userRefsFunction = m_currentFunction;
        m_userRefsIndexed = users.size();
    }
    static const std::vector<SSARef> none;
    const auto found = m_userRefsByRegister.find(reg);
    return found == m_userRefsByRegister.end() ? none : found->second;
}

const ASTLifterFunctionState::OlderValues &ASTLifter::OlderValuesOf(uint8_t reg) {
    const auto &refs = UserRefsOfRegister(reg);
    const auto [it, inserted] = m_olderValues.try_emplace(reg);
    auto &older = it->second;
    if (!inserted)
        return older;
    std::vector<SSARef> sorted(refs.begin(), refs.end());
    std::ranges::sort(sorted, {}, &SSARef::version);
    OlderValues::Prefix running;
    boost::unordered_flat_set<int32_t> seenBlocks;
    boost::unordered_flat_set<uint32_t> seenLoops;
    older.versions.reserve(sorted.size());
    older.prefix.reserve(sorted.size());
    static const std::vector<LiftedInstruction *> unread;
    for (const auto &ref : sorted) {
        const auto found = m_currentFunction->users.find(ref);
        const auto &users = found == m_currentFunction->users.end() ? unread : found->second;
        const auto &span = UserSpanOf(ref, users);
        running.lastIndex = (std::max)(running.lastIndex, span.lastIndex);
        running.phi = running.phi || span.phi;
        running.referenceCaptured = running.referenceCaptured || m_referenceCapturedValues.contains(ref);
        for (const auto *user : users) {
            running.read = running.read || user->operation != LiftedOperation::PHI;
            // a variable captured by value is never set again
            running.captured =
                running.captured || (user->operation == LiftedOperation::CAPTURE && (m_registersShuffled || user->operands[0].value.imm.n != LCT_VAL));
            if (const int32_t merge = m_livePhis.contains(user) ? DefinitionBlock(user) : -1; merge >= 0 && m_currentFunction->basicBlocks[merge].lpHead)
                running.lastMerge = (std::max)(running.lastMerge, m_currentFunction->basicBlocks[merge].lpHead->instructionIndex);
            running.forPrep = running.forPrep || user->operation == LiftedOperation::FORGPREP || user->operation == LiftedOperation::FORGPREP_NEXT ||
                              user->operation == LiftedOperation::FORGPREP_INEXT || user->operation == LiftedOperation::FORNPREP;
        }
        const size_t position = older.versions.size();
        older.versions.push_back(ref.version);
        older.prefix.push_back(running);
        const auto *definition = m_currentFunction->GetDefinition({LiftedOperandType::Register, {ref.regIndex}, ref.version});
        // a parameter's entry value is defined where the function starts
        const bool parameter = ref.version == 0 && ref.regIndex < m_currentFunction->lpLiftedFunction->lpDeserialized->numparams;
        const int32_t there = definition ? DefinitionBlock(definition) : parameter ? 0 : -1;
        if (seenBlocks.insert(there).second)
            older.blocks.emplace_back(position, there);
        if (there >= 0)
            for (const uint32_t loop : LoopsAround(there)) {
                if (seenLoops.insert(loop).second)
                    older.loops.emplace_back(position, loop);
                if (std::ranges::contains(older.outlived, loop))
                    continue;
                // a read laid out before the back edge sits on a path that leaves from inside the body
                const int32_t last = std::get<1>(LoopSpanOf(loop));
                if (std::ranges::any_of(users, [&](const LiftedInstruction *user) {
                        const bool merge = user->operation == LiftedOperation::PHI;
                        if (merge && !m_livePhis.contains(user))
                            return false;
                        const int32_t at = merge ? DefinitionBlock(user) : BlockOf(user);
                        const auto *place = !merge ? user : at >= 0 ? m_currentFunction->basicBlocks[at].lpHead : nullptr;
                        return at >= 0 && place && place->instructionIndex > last && !std::ranges::contains(LoopsAround(at), loop);
                    }))
                    older.outlived.push_back(loop);
            }
    }
    if (!older.blocks.empty() && older.blocks.front().second >= 0) {
        const auto &nest = m_loopsOfBlock[older.blocks.front().second];
        while (older.uniformBlocks < older.blocks.size() && older.blocks[older.uniformBlocks].second >= 0 &&
               m_loopsOfBlock[older.blocks[older.uniformBlocks].second] == nest)
            ++older.uniformBlocks;
    }
    return older;
}

void ASTLifter::DeferChildLift(AnalyzedFunction &function, const std::shared_ptr<BlockStatementNode> &body) {
    if (t_pendingChildLifts->size() >= t_closureCopies)
        throw Fission::DecompilerError("malformed bytecode: closures unfold into too many copies");
    function.givenAt = static_cast<int64_t>(t_pendingChildLifts->size());
    t_pendingChildLifts->push_back({&function, function.Given(), body, m_debugNotes, m_inlineSources, {}, nullptr, m_keepUnreadLocals});
    g_pendingClones->unfilled.insert(body.get());
}

void ASTLifter::DeferChildParam(int32_t index, const std::shared_ptr<Identifier> &name) { t_pendingChildLifts->back().params.emplace_back(index, name); }

// A proto's lifted/analyzed function is shared by every closure site that names it, wherever that site
// lives: BytecodeLifter attaches each proto once, under the first parent that reaches it, so a site in
// another function resolves its child through this map instead of that function's own child list.
static thread_local std::unordered_map<uint32_t, AnalyzedFunction *> *t_liftedFunctionsByBytecodeId = nullptr;

// The child a closure instruction names: the current function's own child when it has one, else the
// function lifted for that proto id.
static AnalyzedFunction *FindChildFunction(AnalyzedFunction &current, uint32_t bytecodeId) {
    for (auto &inner : current.innerFunctions)
        if (inner.lpLiftedFunction->lpDeserialized->bytecodeId == bytecodeId)
            return &inner;
    if (t_liftedFunctionsByBytecodeId) {
        if (const auto found = t_liftedFunctionsByBytecodeId->find(bytecodeId); found != t_liftedFunctionsByBytecodeId->end())
            return found->second;
    }
    return nullptr;
}

// Nested closures are lifted from a worklist after their parent, so nesting depth never reaches the native stack.
// Lambda-lifted bodies are self-contained (every captured variable became a leading parameter), so one
// copy can live at the top of the chunk and be shared by every closure site of the decompilation.
static thread_local std::unordered_map<uint32_t, std::string> t_lambdaImpl;
static thread_local std::unordered_set<std::string> t_lambdaImplNames;
static thread_local std::vector<std::pair<uint32_t, std::shared_ptr<Statement>>> t_lambdaImplDecls;

void SetForcedClosureLifting(bool enabled) { t_forcedLambdaLift = enabled; }

void SetLiftFailuresContained(bool enabled) { t_containsLiftFailures = enabled; }

size_t TakeContainedLiftFailures() { return std::exchange(t_containedLiftFailures, 0); }

void ASTLifter::SeedAnonymousNames(const std::string &bytecode, const std::vector<std::string> &strings) {
    uint64_t hash = 0xcbf29ce484222325ull;
    for (const char byte : bytecode)
        hash = (hash ^ static_cast<uint8_t>(byte)) * 0x100000001b3ull;
    m_chunkHash = static_cast<uint32_t>(hash ^ (hash >> 32));
    m_anonymousUses.clear();
    // a chunk may spell the name out itself
    const auto taken = [&] {
        const auto prefix = std::format("anon_{}_", m_chunkHash);
        return std::ranges::any_of(strings, [&](const std::string &text) { return text.starts_with(prefix); });
    };
    while (taken())
        ++m_chunkHash;
}

ASTFunction ASTLifter::Lift(AnalyzedFunction &analyzedFunction) {
    if (t_pendingChildLifts)
        return LiftBody(analyzedFunction);
    std::vector<PendingChildLift> pending;
    PendingCloneRegistry clones;
    std::unordered_map<uint32_t, AnalyzedFunction *> liftedFunctions;
    std::vector<AnalyzedFunction *> pendingFunctions{&analyzedFunction};
    while (!pendingFunctions.empty()) {
        AnalyzedFunction *function = pendingFunctions.back();
        pendingFunctions.pop_back();
        if (function->lpLiftedFunction && function->lpLiftedFunction->lpDeserialized)
            liftedFunctions[function->lpLiftedFunction->lpDeserialized->bytecodeId] = function;
        for (auto &inner : function->innerFunctions)
            pendingFunctions.push_back(&inner);
    }
    // the compiler inlines a chain of closures into a graph that unfolds twice a level
    t_closureCopies = 4096;
    for (const auto &function : liftedFunctions | std::views::values)
        t_closureCopies += 8 * static_cast<size_t>(std::ranges::count_if(function->lpLiftedFunction->instructions, [](const LiftedInstruction &instruction) {
                               return instruction.operation == LiftedOperation::NEWCLOSURE || instruction.operation == LiftedOperation::DUPCLOSURE;
                           }));
    if (t_forcedLambdaLift)
        t_closureCopies = 50000;
    t_lambdaImpl.clear();
    t_lambdaImplNames.clear();
    t_lambdaImplDecls.clear();
    t_lambdaBoxRewrite.clear();
    t_currentBoxNames.clear();
    t_generatedForwarders.clear();
    t_authoritativeBoxNames.clear();
    t_pendingChildLifts = &pending;
    g_pendingClones = &clones;
    t_liftedFunctionsByBytecodeId = &liftedFunctions;
    struct Reset {
        ~Reset() {
            t_pendingChildLifts = nullptr;
            g_pendingClones = nullptr;
            t_liftedFunctionsByBytecodeId = nullptr;
        }
    } reset;
    struct ReleaseState {
        ASTLifter *lifter;
        ~ReleaseState() { lifter->ReleaseRetainedState(); }
    } releaseState{this};
    m_reassignedGlobals.clear();
    m_hadShuffledRegisters = false;
    for (const auto &[_, function] : liftedFunctions)
        for (const auto &inst : function->lpLiftedFunction->instructions)
            if (inst.operation == LiftedOperation::SETGLOBAL && inst.operands.size() > 1)
                m_reassignedGlobals.insert(std::get<std::string>(function->lpLiftedFunction->lpDeserialized->constants[inst.operands[1].value.imm.k].constantData));
    auto result = LiftRouted(*this, analyzedFunction);
    for (size_t i = 0; i < pending.size(); ++i) {
        Fission::CheckDecompileDeadline();
        RunPendingChildLift(i);
    }
    for (const auto &item : pending)
        m_hadShuffledRegisters = m_hadShuffledRegisters || item.shuffled;
    for (const auto &name : t_authoritativeBoxNames)
        if (!BoxCapturedLocalInBlock(result.statements, name))
            throw Fission::DecompilerError("malformed bytecode: captured local has no declaration");
    return result;
}

std::vector<std::shared_ptr<Statement>> TakeHoistedClosureImpls() {
    // a body names the bodies of the functions in it, which the compiler numbered first
    std::ranges::sort(t_lambdaImplDecls, {}, &std::pair<uint32_t, std::shared_ptr<Statement>>::first);
    std::vector<std::shared_ptr<Statement>> impls;
    for (auto &impl : t_lambdaImplDecls | std::views::values)
        impls.push_back(std::move(impl));
    t_lambdaImplDecls.clear();
    return impls;
}

void ASTLifter::ReleaseRetainedState() {
    // m_blockLifts owns every lift, and each lift may own its successor. Releasing the map can then
    // destroy one long chain recursively, so unlink the chains iteratively first. Detaching each
    // successor as we go makes a revisited node end the walk without allocating.
    for (const auto &entry : m_blockLifts) {
        auto lift = entry.second;
        while (lift) {
            auto successor = std::move(lift->successor);
            lift = std::move(successor);
        }
    }
    static_cast<ASTLifterFunctionState &>(*this) = {};
    m_inlineSources.reset();
    m_currentFunction = nullptr;
    if (!m_debugFunction.empty()) {
        m_debugFunction.clear();
        m_debugFunction.shrink_to_fit();
    }
}

bool ASTLifter::TryLambdaLiftClosure(
    const LiftedInstruction &inst, int32_t siteIndex, AnalyzedFunction &target, const DeserializedFunction &proto,
    const std::vector<std::pair<std::string, int32_t>> &captures, bool capturesSelf, const std::string &funcName,
    std::vector<std::shared_ptr<Statement>> &statements
) {
    if (!t_forcedLambdaLift)
        return false;
    // The proto's upvalue *names* may be absent (the inliner drops them); the count that matters is
    // nups, because the body reads upvalue i and that becomes parameter i.
    if (captures.empty() || capturesSelf || captures.size() != static_cast<size_t>(proto.nups))
        return false;

    for (const auto &[name, mode] : captures) {
        // VAL captures snapshot a value at creation; forwarding would read it at call time instead.
        if (mode == 0 || !IsValidLuauIdent(name))
            return false;
    }
    std::vector<std::string> siteCaptureNames;
    for (const auto &[name, mode] : captures)
        siteCaptureNames.push_back(name);
    // A captured register name is a local of an enclosing function. The site-box path cannot write a
    // value back into such a local from a hoisted forwarder without shadowing it, so those keep the
    // bounded refusal; only upvalue-style captures (where the write-back is a real upvalue store) are
    // lifted.
    // Register-named captures reach the site-box path. A single capture at plain scope is made
    // authoritative below; multi-capture sites (e.g. a closure over many locals) keep the site-box
    // behaviour they had, which lets the lift dedupe their bodies instead of unfolding them.

    // A single captured upvalue inside a one-cell box is that cell, whatever name the decompiler gave
    // it: the box holds exactly the parent's one upvalue. Sharing it positionally keeps the chain
    // linear without guessing about locals.
    const bool sharesByPosition = !t_currentBoxNames.empty() && t_currentBoxNames != siteCaptureNames && captures.size() == 1 &&
                                  t_currentBoxNames.size() == 1 && captures.front().second == 2;
    if (!t_currentBoxNames.empty() && t_currentBoxNames != siteCaptureNames && !sharesByPosition) {
        return false;
    }

    const uint32_t id = proto.bytecodeId;
    std::string implName;
    if (const auto existing = t_lambdaImpl.find(id); existing != t_lambdaImpl.end()) {
        implName = existing->second;
    } else {
        implName = std::format("impl_{}", id);
        while (t_lambdaImplNames.contains(implName))
            implName += "_";
        t_lambdaImplNames.insert(implName);

        auto body = Fission::MakeShared<BlockStatementNode>();
        DeferChildLift(target, body);
        // Captures travel in one table so the body's writes reach the caller's variables.
        std::vector<std::string> captureNames;
        for (const auto &[name, mode] : captures)
            captureNames.push_back(name);
        t_lambdaBoxRewrite[body.get()] = captureNames;
        t_pendingChildLifts->back().ownsBox = true;
        std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>> args;
        int32_t index = 0;
        args[index++] = Fission::MakeShared<FunctionArgumentExpression>(
            Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>("__box")), std::nullopt
        );
        for (int32_t j = 0; j < proto.numparams; ++j) {
            std::string argName = target.GetVarName(j, 0);
            if (argName.empty() || argName == std::format("v{}", j))
                argName = std::format("a{}", j);
            args[index++] = Fission::MakeShared<FunctionArgumentExpression>(
                Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(argName)), std::nullopt
            );
        }
        if (proto.isvararg)
            args[index] = Fission::MakeShared<FunctionArgumentExpression>(
                Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>("...")), std::nullopt
            );
        auto implDecl = Fission::MakeShared<FunctionDeclarationNode>(implName, proto.numparams + 1, args, proto.isvararg, body, true);
        implDecl->bIsHoistedImpl = true;
        implDecl->bNative = (proto.flags & LPF_NATIVE_FUNCTION) != 0;
        t_lambdaImplDecls.emplace_back(id, implDecl);
        t_lambdaImpl.emplace(id, implName);
    }

    // local function <name>(...)
    //     local __box = { <captures...> }
    //     local __r = table.pack(impl_<id>(__box, ...))
    //     <capture> = __box[k]      -- writes inside the body land here
    //     return table.unpack(__r, 1, __r.n)
    // end
    const auto identifier = [](const std::string &name) { return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(name)); };
    const auto tableMember = [](const std::string &key) {
        return Fission::MakeShared<MemberExpressionNode>(Fission::MakeShared<IdentifierExpressionNode>(GlobalIdentifier("table")), key);
    };
    const auto boxMember = [&identifier](int32_t index) {
        auto member = Fission::MakeShared<MemberExpressionNode>(Fission::MakeShared<NumberLiteralNode>(index));
        member->table = identifier("__box");
        return member;
    };

    std::vector<std::string> forwardNames;
    for (const auto &[name, mode] : captures)
        forwardNames.push_back(name);
    const auto enclosingIndex = [&](const std::string &name) {
        for (size_t j = 0; j < t_currentBoxNames.size(); ++j)
            if (t_currentBoxNames[j] == name)
                return static_cast<int32_t>(j) + 1;
        return int32_t(-1);
    };
    // Same captures as the body we are inside: hand the same table down, no copy and no write-back.
    const bool sharesEnclosingBox = (!t_currentBoxNames.empty() && t_currentBoxNames == forwardNames) || sharesByPosition;
    // Captures that are plain register names are locals of the enclosing function. Writing them back
    // from inside the forwarder would make the declaration hoister introduce shadowing locals, so the
    // box is created once at the site and the forwarder only closes over it.
    const auto isRegisterName = [](const std::string &name) {
        if (name.size() < 2 || name[0] != 'v')
            return false;
        for (size_t i = 1; i < name.size(); ++i)
            if ((name[i] < '0' || name[i] > '9') && name[i] != '_')
                return false;
        return true;
    };
    bool localsOnly = !sharesEnclosingBox;
    for (const auto &name : forwardNames)
        localsOnly = localsOnly && isRegisterName(name);
    // A single register-named capture can be made authoritative: the declaration becomes the cell and
    // every later read goes through it, so the forwarder shares it without any write-back.
    const bool authoritativeBox = t_forcedLambdaLift && !sharesEnclosingBox && forwardNames.size() == 1 && isRegisterName(forwardNames.front());

    auto forwardBody = Fission::MakeShared<BlockStatementNode>();
    t_generatedForwarders.insert(forwardBody.get());
    if (authoritativeBox) {
        t_authoritativeBoxNames.insert(forwardNames.front());
        std::vector<std::shared_ptr<Expression>> sharedArgs;
        sharedArgs.push_back(identifier(forwardNames.front()));
        sharedArgs.push_back(Fission::MakeShared<VarArgExpression>());
        forwardBody->body.push_back(
            Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{
                Fission::MakeShared<CallExpressionNode>(identifier(implName), sharedArgs, std::vector<std::shared_ptr<Expression>>{}, true, false)
            })
        );
    } else if (sharesEnclosingBox) {
        std::vector<std::shared_ptr<Expression>> sharedArgs;
        sharedArgs.push_back(identifier("__box"));
        sharedArgs.push_back(Fission::MakeShared<VarArgExpression>());
        forwardBody->body.push_back(
            Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{
                Fission::MakeShared<CallExpressionNode>(identifier(implName), sharedArgs, std::vector<std::shared_ptr<Expression>>{}, true, false)
            })
        );
    } else if (localsOnly) {
        std::vector<std::shared_ptr<Expression>> siteValues;
        for (const auto &name : forwardNames)
            siteValues.push_back(identifier(name));
        statements.push_back(Fission::MakeShared<VariableDeclarationNode>(identifier("__b"), Fission::MakeShared<TableLiteralNode>(siteValues)));
        std::vector<std::shared_ptr<Expression>> sharedArgs;
        sharedArgs.push_back(identifier("__b"));
        sharedArgs.push_back(Fission::MakeShared<VarArgExpression>());
        forwardBody->body.push_back(
            Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{
                Fission::MakeShared<CallExpressionNode>(identifier(implName), sharedArgs, std::vector<std::shared_ptr<Expression>>{}, true, false)
            })
        );
    } else {
        std::vector<std::shared_ptr<Expression>> boxValues;
        for (const auto &[name, mode] : captures) {
            const int32_t boxed = enclosingIndex(name);
            boxValues.push_back(boxed >= 0 ? std::shared_ptr<Expression>(boxMember(boxed)) : std::shared_ptr<Expression>(identifier(name)));
        }
        forwardBody->body.push_back(Fission::MakeShared<VariableDeclarationNode>(identifier("__b"), Fission::MakeShared<TableLiteralNode>(boxValues)));
        std::vector<std::shared_ptr<Expression>> implArgs;
        implArgs.push_back(identifier("__b"));
        implArgs.push_back(Fission::MakeShared<VarArgExpression>());
        std::vector<std::shared_ptr<Expression>> packArgs;
        packArgs.push_back(Fission::MakeShared<CallExpressionNode>(identifier(implName), implArgs, std::vector<std::shared_ptr<Expression>>{}, true, false));
        forwardBody->body.push_back(
            Fission::MakeShared<VariableDeclarationNode>(
                identifier("__r"),
                Fission::MakeShared<CallExpressionNode>(tableMember("pack"), packArgs, std::vector<std::shared_ptr<Expression>>{}, false, false)
            )
        );
        const auto boxedMember = [&identifier](const char *name, int32_t index) {
            auto member = Fission::MakeShared<MemberExpressionNode>(Fission::MakeShared<NumberLiteralNode>(index));
            member->table = identifier(name);
            return member;
        };
        for (size_t k = 0; k < captures.size(); ++k) {
            const int32_t boxed = enclosingIndex(captures[k].first);
            std::shared_ptr<Expression> target =
                boxed >= 0 ? std::shared_ptr<Expression>(boxMember(boxed)) : std::shared_ptr<Expression>(identifier(captures[k].first));
            forwardBody->body.push_back(Fission::MakeShared<AssignmentStatementNode>(target, boxedMember("__b", static_cast<int32_t>(k) + 1)));
        }
        std::vector<std::shared_ptr<Expression>> unpackArgs;
        unpackArgs.push_back(identifier("__r"));
        unpackArgs.push_back(Fission::MakeShared<NumberLiteralNode>(1));
        unpackArgs.push_back(Fission::MakeShared<MemberExpressionNode>(identifier("__r"), "n"));
        forwardBody->body.push_back(
            Fission::MakeShared<ReturnStatementNode>(std::vector<std::shared_ptr<Expression>>{
                Fission::MakeShared<CallExpressionNode>(tableMember("unpack"), unpackArgs, std::vector<std::shared_ptr<Expression>>{}, false, false)
            })
        );
    }
    std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>> forwardArgs;
    forwardArgs[0] = Fission::MakeShared<FunctionArgumentExpression>(identifier("..."), std::nullopt);
    {
        auto forwarder = Fission::MakeShared<FunctionDeclarationNode>(funcName, 0, forwardArgs, true, forwardBody, true);
        // The scoping pass reads captures, not the body, to decide whether a declaration is used
        // outside a block; the implementation is referenced only from here.
        forwarder->capturedNames.insert(implName);
        for (const auto &name : forwardNames)
            forwarder->capturedNames.insert(name);
        statements.push_back(forwarder);
    }
    for (size_t k = 0; k < captures.size(); ++k)
        m_emission.MarkEmitted(siteIndex + 1 + static_cast<int32_t>(k));
    m_definedRegisters.insert(inst.operands[0].value.reg);
    m_currentFunction->SetVariableName(inst.operands[0].value.reg, inst.operands[0].ssaVersion, funcName);
    m_emission.MarkEmitted(siteIndex);
    return true;
}

ASTFunction ASTLifter::LiftBody(AnalyzedFunction &analyzedFunction) {
    static_cast<ASTLifterFunctionState &>(*this) = {};
    this->m_currentFunction = &analyzedFunction;
    {
        const auto &all = analyzedFunction.lpLiftedFunction->instructions;
        m_compoundInlined.Index(all);
        m_shouldInlineMemo.Index(all);
        m_inlineBinaryDepth.Index(all);
        m_constructorElementMemo.Index(all);
        m_shouldInlineActive.Index(all);
    }
    // An adversarial allocator routes values through scratch registers: definitions are followed by relay
    // copies (`MOVE` whose source the previous definition just wrote), making copy relays a large share of
    // the moves in a dense copy stream. Ordinary compiler loops and assignments move values between locals,
    // but hardly ever immediately relay a definition through `MOVE` chains at this density.
    if (analyzedFunction.lpLiftedFunction->lpDeserialized->locvars.empty()) {
        const auto &all = analyzedFunction.lpLiftedFunction->instructions;
        size_t moves = 0, relays = 0;
        int32_t previous = -1;
        std::array<int32_t, 256> previousDestination{};
        previousDestination.fill(-1);
        for (size_t idx = 0; idx < all.size(); ++idx) {
            const auto &inst = all[idx];
            if (inst.operation == LiftedOperation::MOVE && inst.operands.size() >= 2 && inst.operands[0].type == LiftedOperandType::Register &&
                inst.operands[1].type == LiftedOperandType::Register) {
                ++moves;
                const int32_t source = inst.operands[1].value.reg;
                if (previous >= 0 && previousDestination[source] == previous)
                    ++relays;
                previousDestination[inst.operands[0].value.reg] = static_cast<int32_t>(idx);
            } else if (!inst.operands.empty() && inst.operands[0].type == LiftedOperandType::Register &&
                       SSABuilder::GetRegisterAccess(inst, 0) == AccessType::Write) {
                previousDestination[inst.operands[0].value.reg] = static_cast<int32_t>(idx);
            }
            if (inst.operation != LiftedOperation::NOP)
                previous = static_cast<int32_t>(idx);
        }
        const bool denseRelays = relays >= 2 && moves * 20 >= all.size() * 7 && relays * 2 >= moves;
        const bool tinyRelays = all.size() <= 12 && moves >= 2 && relays >= 2 && relays == moves;
        if (denseRelays || tinyRelays) {
            m_registersShuffled = true;
            m_hadShuffledRegisters = true;
        }
    }
    std::vector<SSARef> specialized;
    if (m_registersShuffled)
        for (int round = 0; round < 8; ++round) {
            auto batch = Fission::SpecializeCorrelatedReads(analyzedFunction);
            if (batch.empty())
                break;
            specialized.insert(specialized.end(), batch.begin(), batch.end());
        }
    // A shared value tail is legitimately lifted more than once, and each copy deep-clones the
    // tail's AST. In an irreducible CFG the copies nest, so the cost doubles per level; refuse
    // to copy once they outweigh the function.
    m_clonedNodes = 0;
    m_cloneNodeBudget = std::max<std::size_t>(4096, analyzedFunction.lpLiftedFunction->instructions.size() * 8);
    struct CloneCountScope {
        std::size_t *m_previous;
        explicit CloneCountScope(std::size_t &count) : m_previous(g_cloneNodeCount) { g_cloneNodeCount = &count; }
        ~CloneCountScope() { g_cloneNodeCount = m_previous; }
    } cloneCountScope{m_clonedNodes};
    if (m_debugNotes && m_debugNotes->Enabled())
        m_debugFunction = std::format(
            "F{} ({})",
            analyzedFunction.lpLiftedFunction->lpDeserialized ? static_cast<int>(analyzedFunction.lpLiftedFunction->lpDeserialized->bytecodeId) : -1,
            analyzedFunction.lpLiftedFunction->name
        );
    Explain("function {}: lifting {} CFG blocks", m_debugFunction, analyzedFunction.basicBlocks.size());
    for (const auto &instruction : analyzedFunction.lpLiftedFunction->instructions) {
        m_hasClasses |= instruction.operation == LiftedOperation::NEWCLASS;
        if (const int32_t local = AssignedLocal(instruction); local >= 0)
            this->m_assignedRegisters.insert(local);
    }
    const auto &closureInstructions = analyzedFunction.lpLiftedFunction->instructions;
    for (size_t index = 0; index < closureInstructions.size(); ++index)
        if (const auto &instruction = closureInstructions[index]; instruction.operation == LiftedOperation::DUPCLOSURE && instruction.operands.size() > 1) {
            std::vector<std::tuple<int32_t, int32_t, int32_t>> captures;
            for (size_t next = index + 1; next < closureInstructions.size() && closureInstructions[next].operation == LiftedOperation::CAPTURE; ++next) {
                const auto &capture = closureInstructions[next];
                if (capture.operands.size() < 2)
                    break;
                const int32_t mode = capture.operands[0].value.imm.n;
                const auto &source = capture.operands[1];
                captures.emplace_back(mode, mode == 2 ? source.value.imm.n : source.value.reg, mode == 2 ? -1 : source.ssaVersion);
            }
            auto &shared = m_sharedClosures[instruction.operands[1].value.imm.k];
            if (shared.count++ == 0)
                shared.captures = std::move(captures);
            else if (shared.captures != captures)
                shared.sameCaptures = false;
        }

    // Registers that hold a control-flow-materialised boolean (a comparison lowered to a LOADB
    // diamond: `LOAD Rd,bT` in one arm, `LOADNJUMP Rd,bF` in the other). The diamond is collapsed to
    // `Rd = <cond>` only later (DetectBooleanMaterialization), so at table-constructor fold time Rd's
    // def still looks like a plain bool LOAD. Folding it would bake the raw `true`/`false` into the
    // `{ ... }` literal and drop the comparison. Recording the LOADNJUMP-bool targets here lets the
    // fold decline and fall back to sound sequential `t.field = <cond>` stores.
    // Only the diamond's own two loads count; another bool load into a reused register is an ordinary value.
    const auto &liftedInstructions = analyzedFunction.lpLiftedFunction->instructions;
    for (size_t index = 0; index < liftedInstructions.size(); ++index) {
        const auto &i = liftedInstructions[index];
        if (i.operation != LiftedOperation::LOADNJUMP || i.operands.size() < 2 || i.operands[0].type != LiftedOperandType::Register ||
            i.operands[1].type != LiftedOperandType::ImmediateBool)
            continue;
        this->m_diamondBoolLoads.insert(&i);
        if (index + 1 < liftedInstructions.size()) {
            const auto &other = liftedInstructions[index + 1];
            if (other.operation == LiftedOperation::LOAD && other.operands.size() >= 2 && other.operands[0].type == LiftedOperandType::Register &&
                other.operands[0].value.reg == i.operands[0].value.reg && other.operands[1].type == LiftedOperandType::ImmediateBool)
                this->m_diamondBoolLoads.insert(&other);
        }
    }

    // reverse-index definitionMap once: instruction -> its SSARefs. avoids per-instruction full scans (O(N^2)).
    this->m_defsByInstruction.Index(analyzedFunction.lpLiftedFunction->instructions);
    for (const auto &[ref, defInst] : analyzedFunction.definitionMap)
        this->m_defsByInstruction[defInst].second.push_back(ref);

    const auto &instructions = analyzedFunction.lpLiftedFunction->instructions;
    m_nextDefinitionInstruction.assign(instructions.size() + 1, static_cast<int32_t>(instructions.size()));
    // GETVARARGS can acquire an empty definition entry during emission.
    for (size_t index = instructions.size(); index-- > 0;)
        m_nextDefinitionInstruction[index] =
            (m_defsByInstruction.contains(&instructions[index]) || instructions[index].operation == LiftedOperation::GETVARARGS)
                ? static_cast<int32_t>(index)
                : m_nextDefinitionInstruction[index + 1];
    this->m_blockOfInstruction.assign(instructions.size(), -1);
    for (const auto &block : analyzedFunction.basicBlocks)
        if (block.lpHead)
            for (const auto *inst = block.lpHead; inst <= block.lpTail; ++inst)
                this->m_blockOfInstruction[inst - instructions.data()] = static_cast<int32_t>(block.dwBlockId);
    ComputeLoopBodies();
    CollectListStores();
    CollectCompoundAssignments();

    // pre-pass: a loop condition re-evaluates every iteration. A side-effectful def (CALL family)
    // defined OUTSIDE the condition's block must not inline into it; that would move the call
    // into the loop. Marked before lifting so the def's own statement still emits at its site.
    for (const auto &instruction : instructions) {
        const auto *definition = &instruction;
        if (definition->operation != LiftedOperation::CALL && definition->operation != LiftedOperation::CALLFB &&
            definition->operation != LiftedOperation::NAMECALL)
            continue;
        const auto defs = m_defsByInstruction.find(definition);
        if (defs == m_defsByInstruction.end())
            continue;
        const auto &refs = defs->second;
        const int definitionBlock = BlockOf(definition);
        const LiftedInstruction *crossBlockUser = nullptr;
        for (const auto &ref : refs) {
            if (const auto users = analyzedFunction.users.find(ref); users != analyzedFunction.users.end())
                for (const auto *user : users->second)
                    if (BlockOf(user) != definitionBlock) {
                        crossBlockUser = user;
                        break;
                    }
            if (crossBlockUser)
                break;
        }
        if (crossBlockUser) {
            m_forcedMaterialization.insert(definition);
            ExplainKeep(definition, "call result is consumed in another CFG block", crossBlockUser);
        }
    }
    for (const auto &block : analyzedFunction.basicBlocks) {
        if ((!block.loopHeader.has_value() && !block.loopLatch.has_value()) || !block.lpTail)
            continue;
        const auto tailOp = block.lpTail->operation;
        const bool conditional = tailOp == LiftedOperation::JUMPIF || tailOp == LiftedOperation::JUMPIFNOT || tailOp == LiftedOperation::JUMPIFEQ ||
                                 tailOp == LiftedOperation::JUMPIFNOTEQ || tailOp == LiftedOperation::JUMPIFLE || tailOp == LiftedOperation::JUMPIFNOTLE ||
                                 tailOp == LiftedOperation::JUMPIFLT || tailOp == LiftedOperation::JUMPIFNOTLT || tailOp == LiftedOperation::JUMPXEQK;
        if (!conditional)
            continue;
        for (const auto &o : block.lpTail->operands) {
            if (o.type != LiftedOperandType::Register)
                continue;
            const auto *def = analyzedFunction.GetDefinition(o);
            if (!def)
                continue;
            const auto defOp = def->operation;
            const bool sideEffectful = defOp == LiftedOperation::CALL || defOp == LiftedOperation::CALLFB || defOp == LiftedOperation::NAMECALL ||
                                       defOp == LiftedOperation::FASTCALL || defOp == LiftedOperation::FASTCALL1 || defOp == LiftedOperation::FASTCALL2 ||
                                       defOp == LiftedOperation::FASTCALL2K || defOp == LiftedOperation::FASTCALL3;
            if (sideEffectful && BlockOf(def) != static_cast<int>(block.dwBlockId)) {
                m_forcedMaterialization.insert(def);
                ExplainKeep(def, "inlining would move an outside effect into the loop condition", block.lpTail);
            }
        }
    }

    for (const auto &block : analyzedFunction.basicBlocks) {
        if (!block.lpHead || !block.lpTail)
            continue;
        std::map<std::pair<int32_t, int32_t>, std::vector<const LiftedInstruction *>> setLists;
        for (const auto *instruction = block.lpHead; instruction <= block.lpTail; ++instruction)
            if (instruction->operation == LiftedOperation::SETLIST && instruction->operands.size() >= 2 && analyzedFunction.implicitUses.contains(instruction))
                setLists[{instruction->operands[0].value.reg, instruction->operands[0].ssaVersion}].push_back(instruction);
        if (setLists.empty())
            continue;
        for (const auto *table = block.lpHead; table <= block.lpTail; ++table) {
            if ((table->operation != LiftedOperation::NEWTABLE && table->operation != LiftedOperation::DUPTABLE) || table->operands.empty())
                continue;
            const auto populations = setLists.find({table->operands[0].value.reg, table->operands[0].ssaVersion});
            if (populations == setLists.end())
                continue;
            const auto next = std::upper_bound(populations->second.begin(), populations->second.end(), table);
            if (next == populations->second.end())
                continue;
            const auto *setList = *next;
            const auto &versions = analyzedFunction.implicitUses.at(setList);
            const int32_t startReg = setList->operands[1].value.reg;
            boost::unordered_flat_set<SSARef, std::hash<SSARef>> seen;
            std::function<bool(const LiftedOperand &)> dependsOnLaterClosure = [&](const LiftedOperand &operand) -> bool {
                if (operand.type != LiftedOperandType::Register)
                    return false;
                const SSARef ref{static_cast<uint8_t>(operand.value.reg), operand.ssaVersion};
                if (!seen.insert(ref).second)
                    return false;
                const auto *definition = analyzedFunction.GetDefinition(operand);
                if (!definition)
                    return false;
                if ((definition->operation == LiftedOperation::NEWCLOSURE || definition->operation == LiftedOperation::DUPCLOSURE) &&
                    definition->instructionIndex > table->instructionIndex)
                    return true;
                for (size_t i = 1; i < definition->operands.size(); ++i)
                    if (dependsOnLaterClosure(definition->operands[i]))
                        return true;
                return false;
            };
            for (size_t i = 0; i < versions.size(); ++i) {
                LiftedOperand element{};
                element.type = LiftedOperandType::Register;
                element.value.reg = startReg + static_cast<int32_t>(i);
                element.ssaVersion = versions[i];
                seen.clear();
                if (dependsOnLaterClosure(element)) {
                    m_forcedMaterialization.insert(table);
                    ExplainKeep(table, "constructor element depends on a later closure", setList);
                    break;
                }
            }
        }
    }

    Explain(
        "function {}: forced {} definitions to remain statements because moving them could change effects or closure order", m_debugFunction,
        m_forcedMaterialization.size()
    );

    ASTFunction ast;
    ast.backingFunction = &analyzedFunction;
    analyzedFunction.PopulateNames();
    // checked before its paths were routed; a routed value is written on every path that goes on to read it
    if (analyzedFunction.selectorsFrom == 0)
        RefuseUndefinedReads(analyzedFunction);

    for (int32_t arg = 0; arg < analyzedFunction.lpLiftedFunction->lpDeserialized->numparams; ++arg)
        m_definedRegisters.insert(arg);

    // a merge only joins its inputs into one variable when something reads it; unread merges leave sibling arms independent
    m_livePhis.clear();
    m_mergeSpansOf = nullptr;
    {
        std::vector<const LiftedInstruction *> pending;
        for (const auto &block : analyzedFunction.basicBlocks)
            for (const auto &phi : block.phiNodes) {
                const auto read = analyzedFunction.users.find({static_cast<uint8_t>(phi.operands[0].value.reg), phi.operands[0].ssaVersion});
                if (read != analyzedFunction.users.end() &&
                    std::ranges::any_of(read->second, [](const LiftedInstruction *user) { return user->operation != LiftedOperation::PHI; }) &&
                    m_livePhis.insert(&phi).second)
                    pending.push_back(&phi);
            }
        while (!pending.empty()) {
            const auto *phi = pending.back();
            pending.pop_back();
            for (size_t i = 1; i < phi->operands.size(); ++i)
                if (phi->operands[i].type == LiftedOperandType::Register && phi->operands[i].ssaVersion >= 0)
                    if (const auto *input = analyzedFunction.GetDefinition(phi->operands[i]);
                        input && input->operation == LiftedOperation::PHI && m_livePhis.insert(input).second)
                        pending.push_back(input);
        }
    }

    // what the register of a generic loop's variable held ahead of the loop never gets into the body
    const auto bindsEachPass = [&](const BasicBlock &block, const int32_t reg) -> const LiftedInstruction * {
        const auto *prep = block.lpTail;
        if (!prep || !block.loopLatch || *block.loopLatch >= analyzedFunction.basicBlocks.size() ||
            (prep->operation != LiftedOperation::FORGPREP && prep->operation != LiftedOperation::FORGPREP_NEXT &&
             prep->operation != LiftedOperation::FORGPREP_INEXT))
            return nullptr;
        const auto *next = analyzedFunction.basicBlocks[*block.loopLatch].lpTail;
        const int32_t first = prep->operands[0].value.reg + 3;
        return next && next->operation == LiftedOperation::FORGLOOP && next->operands.size() > 2 && reg >= first &&
                       reg < first + static_cast<int32_t>(next->operands[2].value.imm.n & 0xff)
                   ? next
                   : nullptr;
    };
    // one variable is every version its merges join (a value diamond's arms, a loop's carried value)
    for (const auto &block : analyzedFunction.basicBlocks)
        for (const auto &phi : block.phiNodes)
            for (size_t i = 1; m_livePhis.contains(&phi) && i < phi.operands.size(); ++i)
                if (const auto *binds = bindsEachPass(block, phi.operands[0].value.reg); binds && analyzedFunction.GetDefinition(phi.operands[i]) != binds)
                    continue;
                else if (
                    phi.operands[i].type == LiftedOperandType::Register && phi.operands[i].value.reg == phi.operands[0].value.reg &&
                    phi.operands[i].ssaVersion >= 0
                )
                    m_variableParent[VariableOf({static_cast<uint8_t>(phi.operands[i].value.reg), phi.operands[i].ssaVersion})] =
                        VariableOf({static_cast<uint8_t>(phi.operands[0].value.reg), phi.operands[0].ssaVersion});

    // A shuffled allocator's unread merges are bookkeeping and must not consume their inputs; the
    // compiler's allocation keeps the historical conservative merge-consumer set for other functions.
    m_phiConsumers.clear();
    for (const auto &block : analyzedFunction.basicBlocks)
        for (const auto &phi : block.phiNodes) {
            if (m_registersShuffled && !m_livePhis.contains(&phi))
                continue;
            for (size_t i = 1; i < phi.operands.size(); ++i)
                if (phi.operands[i].type == LiftedOperandType::Register)
                    m_phiConsumers.insert({phi.operands[i].value.reg, phi.operands[i].ssaVersion});
        }
    for (const auto &ref : specialized) {
        if (m_splitBindings.contains(ref))
            continue;
        const auto *definition = analyzedFunction.GetDefinition({LiftedOperandType::Register, {ref.regIndex}, ref.version});
        const auto users = analyzedFunction.users.find(ref);
        if (!definition || definition->operands.empty() || definition->operands[0].type != LiftedOperandType::Register ||
            definition->operands[0].value.reg != ref.regIndex || users == analyzedFunction.users.end())
            continue;
        // a version read where its definition does not dominate stays the register's enclosing variable
        m_pinnedBindings.insert(ref);
        switch (definition->operation) {
        case LiftedOperation::PHI:
        case LiftedOperation::GETVARARGS:
        case LiftedOperation::FORNPREP:
        case LiftedOperation::FORNLOOP:
        case LiftedOperation::FORGPREP:
        case LiftedOperation::FORGPREP_INEXT:
        case LiftedOperation::FORGPREP_NEXT:
        case LiftedOperation::FORGLOOP:
            continue;
        default:
            break;
        }
        if (std::ranges::any_of(users->second, [&](const LiftedInstruction *user) {
                return user->operation == LiftedOperation::CAPTURE || (user->operation == LiftedOperation::PHI && m_livePhis.contains(user));
            }))
            continue;
        m_pinnedBindings.erase(ref);
        m_splitBindings.insert(ref);
        analyzedFunction.ssaOverrides.Set(ref, std::format("v{}_{}", ref.regIndex, ref.version));
    }

    // pre-pass: a VAL/REF closure capture aliases an upvalue to its source local's name. Set that
    // override BEFORE lifting any statement, so the source local's declaration AND every use are emitted
    // under the upvalue's debug name; consistent with the closure's reference. The closure handler sets
    // the same override, but only when it runs; a source defined earlier would by then already have been
    // emitted under its default name and be dead-stripped (the closure's upvalue read no longer matching
    // it). SSA-keyed, so register reuse cannot cross-rename an unrelated local.
    {
        const auto &instrs = analyzedFunction.lpLiftedFunction->instructions;
        const auto &constants = analyzedFunction.lpLiftedFunction->lpDeserialized->constants;
        const auto &subs = analyzedFunction.lpLiftedFunction->lpDeserialized->subfunctions;
        // Lifted locals lose their `do` scope, so a debug name shared with a global would capture it.
        const std::function<void(const LiftedFunction &)> collectGlobals = [&](const LiftedFunction &function) {
            const auto &functionConstants = function.lpDeserialized->constants;
            if (std::any_of(functionConstants.begin(), functionConstants.end(), [](const LuauConstant &constant) { return constant.kType == LUA_TVECTOR; }))
                m_globalNames.insert("Vector3");
            auto add = [&](int32_t index) {
                if (index >= 0 && static_cast<size_t>(index) < functionConstants.size() && functionConstants[index].kType == LUA_TSTRING)
                    m_globalNames.insert(std::get<std::string>(functionConstants[index].constantData));
            };
            for (const auto &global : function.instructions)
                if ((global.operation == LiftedOperation::GETGLOBAL || global.operation == LiftedOperation::SETGLOBAL) && global.operands.size() >= 2)
                    add(global.operands[1].value.imm.k);
                else if (global.operation == LiftedOperation::GETIMPORT && global.operands.size() >= 3)
                    add(static_cast<int32_t>(global.operands[2].value.imm.u >> 20) & 1023);
                else if ((global.operation == LiftedOperation::FASTCALL || global.operation == LiftedOperation::FASTCALL1 ||
                          global.operation == LiftedOperation::FASTCALL2 || global.operation == LiftedOperation::FASTCALL2K ||
                          global.operation == LiftedOperation::FASTCALL3) &&
                         !global.operands.empty())
                    m_fastcalledBuiltins.insert(global.operands[0].value.imm.n);
            for (const auto &child : function.subfunctions)
                collectGlobals(child);
        };
        collectGlobals(*analyzedFunction.lpLiftedFunction);
        const auto localName = [&](const std::string &name, uint8_t reg) {
            if (!m_globalNames.contains(name))
                return name;
            std::string renamed = std::format("{}_{}", name, reg);
            for (int index = 2; m_globalNames.contains(renamed); ++index)
                renamed = std::format("{}_{}_{}", name, reg, index);
            return renamed;
        };
        std::unordered_map<std::string, SSARef> captureNameOwners;
        // a by-reference capture owns every value its local takes, not only the captured one
        std::unordered_map<std::string, std::unordered_set<SSARef>> captureNameRoots;
        boost::unordered_flat_map<std::string, const LuauLocalVar *> captureNameLocals;
        // captures by value of one variable, taken on different ways, share the name of the first
        boost::unordered_flat_map<SSARef, std::string, std::hash<SSARef>> valueCaptureNames;
        std::unordered_map<SSARef, std::string> referenceCaptureNames;
        std::optional<std::array<int, 256>> definitionCountsCache;
        const auto definitionCounts = [&]() -> const std::array<int, 256> & {
            if (!definitionCountsCache) {
                definitionCountsCache.emplace();
                definitionCountsCache->fill(0);
                for (const auto &[ref, definition] : analyzedFunction.definitionMap)
                    if (definition && definition->operation != LiftedOperation::PHI)
                        ++(*definitionCountsCache)[ref.regIndex];
            }
            return *definitionCountsCache;
        };
        std::optional<std::array<std::vector<std::pair<int32_t, const LiftedInstruction *>>, 256>> definitionsByRegisterCache;
        // a register's definitions in the order the definition map holds them
        const auto registerDefinitions = [&](uint8_t reg) -> const std::vector<std::pair<int32_t, const LiftedInstruction *>> & {
            if (!definitionsByRegisterCache) {
                definitionsByRegisterCache.emplace();
                for (const auto &[ref, definition] : analyzedFunction.definitionMap)
                    if (definition)
                        (*definitionsByRegisterCache)[ref.regIndex].emplace_back(ref.version, definition);
            }
            return (*definitionsByRegisterCache)[reg];
        };
        // which of its register's versions the value of a definition runs on into through single-use temporaries; the walk
        // is the same whatever the cell holds, so it is taken once
        boost::unordered_flat_map<SSARef, std::vector<int32_t>, std::hash<SSARef>> feedTargetsCache;
        const auto feedTargets = [&](uint8_t reg, int32_t version) -> const std::vector<int32_t> & {
            const auto [entry, fresh] = feedTargetsCache.try_emplace(SSARef{reg, version});
            if (!fresh)
                return entry->second;
            auto &targets = entry->second;
            // the callee, a method's object or the inner part of an index chain, in the register the result lands in, is no local, nor is
            // an argument or a list's item computed where it is read
            const auto *definition = analyzedFunction.GetDefinition(LiftedOperand{LiftedOperandType::Register, {reg}, version});
            const bool copied = definition && definition->operation == LiftedOperation::MOVE;
            const auto isFrame = [&](const LiftedInstruction &user, bool single) {
                if (user.operands.size() < 2 || user.operands[0].value.reg != reg)
                    return false;
                switch (user.operation) {
                case LiftedOperation::CALL:
                case LiftedOperation::CALLFB:
                    return true;
                case LiftedOperation::GETTABLE:
                case LiftedOperation::GETTABLEKS:
                case LiftedOperation::GETTABLEN:
                    return single && !copied && user.operands[1].value.reg == reg;
                case LiftedOperation::NAMECALL:
                    return !copied && user.operands[1].value.reg == reg;
                default:
                    return false;
                }
            };
            std::vector<SSARef> pending{SSARef{reg, version}};
            for (int steps = 0; !pending.empty() && steps < 32; ++steps) {
                const SSARef current = pending.back();
                pending.pop_back();
                const auto users = analyzedFunction.users.find(current);
                if (users == analyzedFunction.users.end())
                    continue;
                for (const auto *user : users->second) {
                    if (user->operation == LiftedOperation::PHI)
                        continue;
                    if (current.regIndex == reg &&
                        (isFrame(*user, users->second.size() == 1) || (user->operation != LiftedOperation::NAMECALL && FillsFrameOf(*user, reg))))
                        continue;
                    const auto outputs = m_defsByInstruction.find(user);
                    if (outputs == m_defsByInstruction.end())
                        continue;
                    for (const SSARef &output : outputs->second) {
                        if (output.regIndex == reg)
                            targets.push_back(output.version);
                        // a value read more than once is a local of its own, not a temporary of the write
                        if (const auto outputUsers = analyzedFunction.users.find(output);
                            output.regIndex != reg && outputUsers != analyzedFunction.users.end() && outputUsers->second.size() == 1)
                            pending.push_back(output);
                    }
                }
            }
            return targets;
        };
        // the definitions a captured cell can grow by: phis, and writes whose value runs on into another of the register's
        std::array<std::optional<std::vector<std::pair<int32_t, const LiftedInstruction *>>>, 256> cellGrowersCache;
        const auto cellGrowers = [&](uint8_t reg) -> const std::vector<std::pair<int32_t, const LiftedInstruction *>> & {
            auto &growers = cellGrowersCache[reg];
            if (!growers) {
                growers.emplace();
                for (const auto &[version, definition] : registerDefinitions(reg))
                    if (definition->operation == LiftedOperation::PHI || !feedTargets(reg, version).empty())
                        growers->emplace_back(version, definition);
            }
            return *growers;
        };
        // per register, the growers a version's arrival can wake: phis reading it, its own definition, writes feeding it
        struct CellIndex {
            boost::unordered_flat_map<int32_t, std::vector<uint32_t>> phisReading;
            boost::unordered_flat_map<int32_t, std::vector<uint32_t>> growerOf;
            boost::unordered_flat_map<int32_t, std::vector<uint32_t>> feeding;
        };
        std::unordered_map<uint8_t, CellIndex> cellIndexCache;
        const auto cellIndex = [&](uint8_t reg) -> const CellIndex & {
            const auto [entry, fresh] = cellIndexCache.try_emplace(reg);
            if (!fresh)
                return entry->second;
            auto &index = entry->second;
            const auto &growers = cellGrowers(reg);
            const auto add = [](std::vector<uint32_t> &list, uint32_t at) {
                if (list.empty() || list.back() != at)
                    list.push_back(at);
            };
            for (uint32_t at = 0; at < growers.size(); ++at) {
                const auto &[version, definition] = growers[at];
                add(index.growerOf[version], at);
                if (definition->operation == LiftedOperation::PHI)
                    for (auto input = definition->operands.begin() + 1; input != definition->operands.end(); ++input)
                        add(index.phisReading[input->ssaVersion], at);
                for (const int32_t target : feedTargets(reg, version))
                    add(index.feeding[target], at);
            }
            return index;
        };
        // a register's definitions by position, each with its place in the definition map's order
        std::array<std::optional<std::vector<std::pair<int32_t, size_t>>>, 256> definitionsByPositionCache;
        const auto definitionsByPosition = [&](uint8_t reg) -> const std::vector<std::pair<int32_t, size_t>> & {
            auto &ordered = definitionsByPositionCache[reg];
            if (!ordered) {
                ordered.emplace();
                const auto &definitions = registerDefinitions(reg);
                for (size_t at = 0; at < definitions.size(); ++at)
                    ordered->emplace_back(definitions[at].second->instructionIndex, at);
                std::ranges::sort(*ordered);
            }
            return *ordered;
        };
        const auto &upvalueCloses = analyzedFunction.lpLiftedFunction->upvalueCloses;
        const bool closesSorted = std::ranges::is_sorted(upvalueCloses);
        // the closes from the first at or past `from` on; all of them when they are not in position order
        const auto closesFrom = [&](int32_t from) {
            return closesSorted ? std::ranges::lower_bound(upvalueCloses, from, {}, &std::pair<int32_t, uint8_t>::first) : upvalueCloses.begin();
        };
        // the first close at or past `from` that closes `reg` and ends its cell before any return
        const auto cellCloseAfter = [&](uint8_t reg, int32_t from, int32_t captureIndex) {
            for (auto close = closesFrom(from); close != upvalueCloses.end(); ++close)
                if (close->first >= from && close->second <= reg && !ClosesBeforeReturn(close->first, captureIndex))
                    return close->first;
            return static_cast<int32_t>(instrs.size());
        };
        // a loop header ahead of the capture whose back edge leaves after the close merges a later iteration's cell
        const auto mergesPastClose = [&](const LiftedInstruction *phi, int32_t captureIndex, int32_t closeIndex) {
            const int32_t owner = DefinitionBlock(phi);
            if (owner < 0)
                return false;
            const auto &header = analyzedFunction.basicBlocks[owner];
            if (!header.loopLatch || !header.lpHead || header.lpHead->instructionIndex > captureIndex)
                return false;
            const auto *latch = analyzedFunction.basicBlocks[*header.loopLatch].lpTail;
            return latch && latch->instructionIndex >= closeIndex;
        };
        // a cell some pass of a loop leaves open was declared ahead of that loop, and nothing else takes its register there: the values
        // entering the outermost such loop, and those written in it
        struct CarriedCell {
            std::vector<int32_t> entering, inside;
        };
        std::map<std::pair<uint8_t, uint32_t>, CarriedCell> carriedCells;
        const auto carriedCell = [&](uint8_t reg, int32_t captureIndex) -> const CarriedCell * {
            const int32_t at = BlockOf(&instrs[static_cast<size_t>(captureIndex)]);
            if (at < 0 || static_cast<size_t>(at) >= m_loopsOfBlock.size())
                return nullptr;
            std::optional<uint32_t> carrying;
            for (const uint32_t loop : m_loopsOfBlock[at]) {
                if (!ClosedEachPass(reg, loop) && (!carrying || m_loops[loop].members.size() > m_loops[*carrying].members.size()))
                    carrying = loop;
            }
            if (!carrying)
                return nullptr;
            const auto [entry, fresh] = carriedCells.try_emplace({reg, *carrying});
            if (!fresh)
                return &entry->second;
            const auto &blocks = analyzedFunction.basicBlocks;
            const auto &definitions = registerDefinitions(reg);
            const auto &ordered = definitionsByPosition(reg);
            const auto &[first, last, exitHead] = LoopSpanOf(*carrying);
            for (auto def = std::ranges::lower_bound(ordered, std::pair{first, size_t{0}}); def != ordered.end() && def->first <= last; ++def)
                // an arm that leaves the loop is laid out in it but no part of it
                if (const int32_t block = BlockOf(&instrs[static_cast<size_t>(def->first)]);
                    block >= 0 && BlockDominates(static_cast<int32_t>(m_loops[*carrying].header), block))
                    entry->second.inside.push_back(definitions[def->second].first);
            std::vector<uint32_t> pending{m_loops[*carrying].header};
            boost::unordered_flat_set<uint32_t> seen{pending.front()};
            while (!pending.empty()) {
                const uint32_t id = pending.back();
                pending.pop_back();
                if (id == 0 && reg < analyzedFunction.lpLiftedFunction->lpDeserialized->numparams)
                    entry->second.entering.push_back(0);
                for (const uint32_t from : blocks[id].predecessors) {
                    if (std::ranges::contains(m_loopsOfBlock[from], *carrying) || !seen.insert(from).second)
                        continue;
                    std::optional<int32_t> version;
                    for (const auto &phi : blocks[from].phiNodes)
                        if (phi.operands[0].value.reg == reg)
                            version = phi.operands[0].ssaVersion;
                    if (blocks[from].lpHead && blocks[from].lpTail)
                        if (const auto def =
                                std::ranges::upper_bound(ordered, std::pair{blocks[from].lpTail->instructionIndex, std::numeric_limits<size_t>::max()});
                            def != ordered.begin() && std::prev(def)->first >= blocks[from].lpHead->instructionIndex)
                            version = definitions[std::prev(def)->second].first;
                    if (const auto *binds =
                            std::ranges::contains(blocks[from].successors, id) && id != blocks[from].loopExit ? bindsEachPass(blocks[from], reg) : nullptr)
                        for (const auto &[bound, definition] : definitions)
                            if (definition == binds)
                                version = bound;
                    if (version)
                        entry->second.entering.push_back(*version);
                    else
                        pending.push_back(from);
                }
            }
            return &entry->second;
        };
        // a by-reference captured local's values: the captured version, its register's writes until the CLOSEUPVALS ending its scope, and phis of
        // those; `merged` receives the versions the forward phase reached
        const auto referenceCapturedVersions = [&](uint8_t reg, int32_t capturedVersion, int32_t captureIndex, size_t capturesEnd,
                                                   boost::unordered_flat_set<int32_t> *merged) {
            const auto &definitions = registerDefinitions(reg);
            const auto closeIndex = cellCloseAfter(reg, static_cast<int32_t>(capturesEnd), captureIndex);
            // a close on a `break` or `continue` path ends the cell only there: a write the capture reaches around every close is the cell's
            const auto &blocks = analyzedFunction.basicBlocks;
            // the closes that may end the cell, by position, when the function's are not kept in order
            std::vector<int32_t> closes;
            if (!closesSorted) {
                for (const auto &[index, lowest] : upvalueCloses)
                    if (index >= static_cast<int32_t>(capturesEnd) && lowest <= reg)
                        closes.push_back(index);
                std::ranges::sort(closes);
            }
            // on its own path a close ends the cell even if a return follows: the register may take another value before that
            const auto firstEnding = [&](int32_t from, int32_t to) -> std::optional<int32_t> {
                if (!closesSorted) {
                    const auto at = std::ranges::lower_bound(closes, from);
                    return at != closes.end() && *at < to ? std::optional{*at} : std::nullopt;
                }
                for (auto close = closesFrom((std::max)(from, static_cast<int32_t>(capturesEnd))); close != upvalueCloses.end() && close->first < to; ++close)
                    if (close->second <= reg)
                        return close->first;
                return std::nullopt;
            };
            const auto firstClose = [&](const BasicBlock &block, int32_t from) {
                const int32_t past = block.lpTail ? block.lpTail->instructionIndex + 1 : from;
                return firstEnding(from, past).value_or(past);
            };
            // an edge over nothing but NOPs falls through them, and a CLOSEUPVALS lifts to a NOP
            // a jump onto a NOP-only close block was retargeted past it when the block was pruned, so the NOP run ahead of the head is on the edge
            const auto skipsClose = [&](int32_t tail, int32_t head) {
                if (head <= tail + 1)
                    return false;
                int32_t from = head;
                while (from > tail + 1 && instrs[static_cast<size_t>(from - 1)].operation == LiftedOperation::NOP)
                    --from;
                return firstEnding(from, head).has_value();
            };
            std::vector<std::pair<int32_t, int32_t>> spans;
            bool spansBuilt = false;
            // the ranges the cell stays open over; only a write past the close asks
            const auto buildSpans = [&] {
                spansBuilt = true;
                std::vector<std::pair<int32_t, int32_t>> live;
                if (const int32_t start = DefinitionBlock(&instrs[static_cast<size_t>(captureIndex)]); start >= 0) {
                    std::vector<uint8_t> entered(blocks.size(), 0);
                    std::vector<std::pair<int32_t, int32_t>> pending{{start, captureIndex + 1}};
                    while (!pending.empty()) {
                        const auto [id, from] = pending.back();
                        pending.pop_back();
                        const auto &block = blocks[static_cast<size_t>(id)];
                        if (!block.lpHead)
                            continue;
                        const int32_t end = firstClose(block, from);
                        live.emplace_back(from, end);
                        if (end <= block.lpTail->instructionIndex)
                            continue;
                        for (const uint32_t next : block.successors)
                            if (next < blocks.size() && !entered[next] && blocks[next].lpHead && !skipsClose(block.lpTail->instructionIndex, blocks[next].lpHead->instructionIndex)) {
                                entered[next] = 1;
                                pending.emplace_back(static_cast<int32_t>(next), blocks[next].lpHead->instructionIndex);
                            }
                    }
                }
                {
                    auto sorted = live;
                    std::ranges::sort(sorted);
                    for (const auto &range : sorted)
                        if (range.first >= range.second)
                            continue;
                        else if (!spans.empty() && range.first <= spans.back().second)
                            spans.back().second = (std::max)(spans.back().second, range.second);
                        else
                            spans.push_back(range);
                }
            };
            const auto reached = [&](int32_t index) {
                const auto after = std::ranges::upper_bound(spans, index, {}, &std::pair<int32_t, int32_t>::first);
                return after != spans.begin() && index < std::prev(after)->second;
            };
            boost::unordered_flat_set<int32_t> versions{capturedVersion};
            {
                // past both the close and every reached range nothing joins the cell
                int32_t bound = closeIndex;
                // behind a close ahead of a return lies code of another arm, where the register may hold something else
                int32_t armClose = closeIndex;
                for (auto close = closesFrom(static_cast<int32_t>(capturesEnd)); close != upvalueCloses.end(); ++close)
                    if (close->first >= static_cast<int32_t>(capturesEnd) && close->second <= reg) {
                        armClose = (std::min)(armClose, close->first);
                        if (closesSorted)
                            break;
                    }
                const auto &ordered = definitionsByPosition(reg);
                std::vector<size_t> picked;
                for (auto at = std::ranges::upper_bound(ordered, std::pair{captureIndex, std::numeric_limits<size_t>::max()}); at != ordered.end(); ++at) {
                    if (at->first >= armClose && !spansBuilt) {
                        buildSpans();
                        bound = (std::max)(closeIndex, spans.empty() ? closeIndex : spans.back().second);
                    }
                    if (at->first >= bound)
                        break;
                    if (const auto *definition = definitions[at->second].second;
                        definition->operation != LiftedOperation::PHI && (at->first < armClose || reached(at->first)))
                        picked.push_back(at->second);
                }
                // a write ahead of the capture runs after it on the loop's next pass
                int32_t turnsFrom = captureIndex;
                for (const uint32_t loop : m_loopsOfBlock[DefinitionBlock(&instrs[static_cast<size_t>(captureIndex)])])
                    if (const auto *head = blocks[m_loops[loop].header].lpHead)
                        turnsFrom = (std::min)(turnsFrom, head->instructionIndex);
                for (auto at = std::ranges::lower_bound(ordered, std::pair{turnsFrom, size_t{0}}); at != ordered.end() && at->first < captureIndex; ++at) {
                    if (definitions[at->second].second->operation == LiftedOperation::PHI)
                        continue;
                    if (!spansBuilt)
                        buildSpans();
                    if (reached(at->first))
                        picked.push_back(at->second);
                }
                std::ranges::sort(picked);
                for (const size_t at : picked)
                    versions.insert(definitions[at].first);
            }
            if (const auto *carried = carriedCell(reg, captureIndex)) {
                versions.insert(carried->inside.begin(), carried->inside.end());
                versions.insert(carried->entering.begin(), carried->entering.end());
            }
            const auto pastClose = [&](const LiftedInstruction *phi) { return mergesPastClose(phi, captureIndex, closeIndex); };
            const auto &growers = cellGrowers(reg);
            const auto &index = cellIndex(reg);
            boost::unordered_flat_map<uint32_t, bool> pastCloseOf;
            const auto pastCloseAt = [&](uint32_t at) {
                const auto [known, fresh] = pastCloseOf.try_emplace(at, false);
                if (fresh)
                    known->second = pastClose(growers[at].second);
                return known->second;
            };
            // sweeps visit only the growers an arrival woke, in order, so versions arrive as full sweeps would add them
            std::set<uint32_t> sweep;
            std::set<uint32_t> nextSweep;
            const auto wake = [&](const boost::unordered_flat_map<int32_t, std::vector<uint32_t>> &byVersion, int32_t version, int64_t visiting) {
                if (const auto found = byVersion.find(version); found != byVersion.end())
                    for (const uint32_t at : found->second)
                        (static_cast<int64_t>(at) > visiting ? sweep : nextSweep).insert(at);
            };
            const auto runSweeps = [&](auto &&visit) {
                while (!sweep.empty()) {
                    while (!sweep.empty()) {
                        const uint32_t at = *sweep.begin();
                        sweep.erase(sweep.begin());
                        visit(at);
                    }
                    std::swap(sweep, nextSweep);
                }
            };
            for (const int32_t version : versions)
                wake(index.phisReading, version, -1);
            runSweeps([&](uint32_t at) {
                const auto &[version, definition] = growers[at];
                if (definition->operation == LiftedOperation::PHI && !versions.contains(version) && !pastCloseAt(at) &&
                    std::any_of(definition->operands.begin() + 1, definition->operands.end(), [&](const LiftedOperand &input) {
                        return versions.contains(input.ssaVersion);
                    }) &&
                    versions.insert(version).second)
                    wake(index.phisReading, version, at);
            });
            if (merged)
                *merged = versions;
            // The values a merged version was built from are the same cell: a repeat's header phi
            // merges the value written before the loop with the writes inside it, so the initial write
            // has to be recognized as part of the captured local too.
            // `t -= b; t = (t * 7) % m` ahead of the capture reaches the cell's write only through temporaries
            const bool closedAhead = !upvalueCloses.empty() && (!closesSorted || upvalueCloses.front().first < captureIndex);
            const auto feedsCell = [&](int32_t version, const LiftedInstruction *definition) {
                const auto &targets = feedTargets(reg, version);
                return std::ranges::any_of(targets, [&](int32_t target) {
                    if (!versions.contains(target))
                        return false;
                    // a value computed from a cell that is over opens the next one
                    const auto *fed = closedAhead ? analyzedFunction.GetDefinition({LiftedOperandType::Register, {reg}, target}) : nullptr;
                    return !fed || fed->operation == LiftedOperation::PHI || !ClosedBetween(reg, definition, fed);
                });
            };
            // a cell every pass of a loop closes holds nothing from ahead of the pass
            std::optional<uint32_t> pass;
            for (const uint32_t loop : m_loopsOfBlock[DefinitionBlock(&instrs[static_cast<size_t>(captureIndex)])])
                if ((!pass || m_loops[loop].members.size() < m_loops[*pass].members.size()) && ClosedEachPass(reg, loop))
                    pass = loop;
            const auto aheadOfPass = [&](int32_t version) {
                const auto *definition = pass ? analyzedFunction.GetDefinition({LiftedOperandType::Register, {reg}, version}) : nullptr;
                const int32_t block = definition ? DefinitionBlock(definition) : -1;
                return block >= 0 && (!std::ranges::contains(m_loopsOfBlock[block], *pass) ||
                                      (definition->operation == LiftedOperation::PHI && static_cast<uint32_t>(block) == m_loops[*pass].header));
            };
            // nested merges (an `if` inside an `if`) chain phis, so their inputs expand to a fixpoint
            const auto arrive = [&](int32_t version, uint32_t at) {
                if (aheadOfPass(version) || !versions.insert(version).second)
                    return;
                wake(index.growerOf, version, at);
                wake(index.feeding, version, at);
            };
            for (const int32_t version : versions) {
                wake(index.growerOf, version, -1);
                wake(index.feeding, version, -1);
            }
            runSweeps([&](uint32_t at) {
                const auto &[version, definition] = growers[at];
                if (definition->operation == LiftedOperation::PHI && versions.contains(version) && !pastCloseAt(at))
                    for (size_t i = 1; i < definition->operands.size(); ++i)
                        if (definition->operands[i].type == LiftedOperandType::Register)
                            arrive(definition->operands[i].ssaVersion, at);
                if (versions.contains(version))
                    return;
                // `if c then i += 1 end; i += 1`: the arms' merge is the write's operand, so it and its inputs are the cell's too
                if (definition->operation == LiftedOperation::PHI) {
                    const int32_t owner = DefinitionBlock(definition);
                    if (owner >= 0 && blocks[owner].lpHead && blocks[owner].lpHead->instructionIndex < captureIndex && !pastCloseAt(at) &&
                        feedsCell(version, definition))
                        arrive(version, at);
                } else if (definition->instructionIndex < captureIndex && feedsCell(version, definition))
                    arrive(version, at);
            });
            return versions;
        };
        // The CLOSEUPVALS that ends each register's current captured cell. Captures that share it
        // alias one variable; the first of them defines the binding.
        const auto closureProto = [&](const LiftedInstruction &closure) -> LuauProto {
            const int32_t index = closure.operands[1].value.imm.k;
            if (closure.operation == LiftedOperation::DUPCLOSURE && index >= 0 && static_cast<size_t>(index) < constants.size() &&
                std::holds_alternative<LuauProto>(constants[index].constantData))
                return std::get<LuauProto>(constants[index].constantData);
            if (closure.operation == LiftedOperation::NEWCLOSURE && index >= 0 && static_cast<size_t>(index) < subs.size())
                return subs[index];
            return nullptr;
        };
        boost::unordered_flat_map<uint8_t, int32_t> referenceCellClose;
        boost::unordered_flat_map<uint8_t, boost::unordered_flat_set<int32_t>> referenceCellVersions;
        // per register, every version some by-reference capture found in its cell, and the name an unnamed cell gave it
        boost::unordered_flat_map<uint8_t, boost::unordered_flat_set<int32_t>> cellMembers;
        std::unordered_map<uint8_t, std::map<int32_t, std::string>> cellNames;
        // per register, the cell its last by-reference capture worked out, and which naming pass recorded all its versions under which name
        struct HeldCell {
            bool valid = false;
            int32_t close = 0, at = 0;
            int32_t missed = -1; // the last write ahead of the close that the capture's way does not pass
            boost::unordered_flat_set<int32_t> merged, versions;
            int pass = -1;
            std::string name;
        };
        std::unordered_map<uint8_t, HeldCell> heldCells;
        // per register, its phis by the head of the block each merges at
        std::array<std::optional<std::vector<std::pair<int32_t, uint32_t>>>, 256> phisByHeadCache;
        const auto phisByHead = [&](uint8_t reg) -> const std::vector<std::pair<int32_t, uint32_t>> & {
            auto &phis = phisByHeadCache[reg];
            if (!phis) {
                phis.emplace();
                const auto &growers = cellGrowers(reg);
                for (uint32_t at = 0; at < growers.size(); ++at)
                    if (growers[at].second->operation == LiftedOperation::PHI)
                        if (const int32_t owner = DefinitionBlock(growers[at].second); owner >= 0 && analyzedFunction.basicBlocks[owner].lpHead)
                            phis->emplace_back(analyzedFunction.basicBlocks[owner].lpHead->instructionIndex, at);
                std::ranges::sort(*phis);
            }
            return *phis;
        };
        // A later capture in the held cell reaches no version outside it: its seed is in the forward phase's result, a later capture only
        // drops rules, and the rules it adds are the phis merging between the two captures, none of which feeds the cell from outside it.
        const auto holdsCapture = [&](const HeldCell &held, uint8_t reg, int32_t version, int32_t captureIndex, int32_t close) {
            if (!held.valid || held.close != close || held.at >= captureIndex || held.missed > captureIndex || !held.merged.contains(version))
                return false;
            // a write past the close joins only where the capture's reach goes, which differs between the captures
            if (const auto &ordered = definitionsByPosition(reg); !ordered.empty() && ordered.back().first >= close)
                return false;
            const auto &growers = cellGrowers(reg);
            const auto &phis = phisByHead(reg);
            for (auto at = std::ranges::lower_bound(phis, std::pair{held.at, uint32_t{0}}); at != phis.end() && at->first < captureIndex; ++at) {
                const auto &[phiVersion, phi] = growers[at->second];
                if (!held.versions.contains(phiVersion) && !mergesPastClose(phi, captureIndex, close) &&
                    std::ranges::any_of(feedTargets(reg, phiVersion), [&](int32_t target) { return held.versions.contains(target); }))
                    return false;
            }
            return true;
        };
        // per register, the debug local ranges already named for its by-reference captures, under the name it last set
        struct LocalSweep {
            std::string name;
            boost::unordered_flat_set<size_t> locals;
        };
        std::unordered_map<uint8_t, LocalSweep> localSweeps;
        for (size_t i = 0; i < instrs.size(); ++i) {
            Fission::CheckDecompileDeadline();
            const auto &inst = instrs[i];
            if (inst.operation != LiftedOperation::DUPCLOSURE && inst.operation != LiftedOperation::NEWCLOSURE)
                continue;
            const int32_t blockId = BlockOf(&inst);
            if (blockId < 0 || analyzedFunction.basicBlocks[static_cast<size_t>(blockId)].bType == BlockType::Dead)
                continue;
            const LuauProto proto = closureProto(inst);
            if (!proto)
                continue;
            // a `local function` enters its debug range only after its captures
            size_t capturesEnd = i + 1;
            while (capturesEnd < instrs.size() && instrs[capturesEnd].operation == LiftedOperation::CAPTURE)
                ++capturesEnd;
            for (size_t capIdx = 0; i + 1 + capIdx < instrs.size() && instrs[i + 1 + capIdx].operation == LiftedOperation::CAPTURE; ++capIdx) {
                const auto &cap = instrs[i + 1 + capIdx];
                const int mode = cap.operands[0].value.imm.n;
                const bool srcIsRegister = cap.operands.size() >= 2 && cap.operands[1].type == LiftedOperandType::Register;
                if ((mode == 0 || mode == 1) && srcIsRegister) {
                    m_capturedRegisters.insert(cap.operands[1].value.reg);
                    const uint8_t reg = static_cast<uint8_t>(cap.operands[1].value.reg);
                    boost::unordered_flat_set<int32_t> capturedVersions;
                    // a capture the held cell holds leaves every set its versions go into as the held capture left it
                    bool held = false;
                    const int32_t cellClose = mode == 1 ? cellCloseAfter(reg, static_cast<int32_t>(capturesEnd), cap.instructionIndex) : 0;
                    auto &heldCell = heldCells[reg];
                    const auto takeVersions = [&] {
                        capturedVersions = referenceCapturedVersions(reg, cap.operands[1].ssaVersion, cap.instructionIndex, capturesEnd, &heldCell.merged);
                        heldCell.versions = capturedVersions;
                        heldCell.valid = true;
                        heldCell.close = cellClose;
                        heldCell.at = cap.instructionIndex;
                        heldCell.pass = -1;
                        heldCell.missed = -1;
                        const auto &ordered = definitionsByPosition(reg);
                        for (auto at = std::ranges::lower_bound(ordered, std::pair{cellClose, size_t{0}});
                             at != ordered.begin() && std::prev(at)->first > cap.instructionIndex; --at) {
                            const auto &[version, definition] = registerDefinitions(reg)[std::prev(at)->second];
                            if (definition->operation != LiftedOperation::PHI && !capturedVersions.contains(version)) {
                                heldCell.missed = std::prev(at)->first;
                                break;
                            }
                        }
                        held = false;
                        for (const int32_t version : capturedVersions)
                            m_referenceCapturedValues.insert({reg, version});
                    };
                    if (mode == 1) {
                        if (holdsCapture(heldCell, reg, cap.operands[1].ssaVersion, cap.instructionIndex, cellClose)) {
                            held = true;
                            heldCell.at = cap.instructionIndex;
                        } else {
                            takeVersions();
                        }
                        m_referenceCaptures[reg].push_back(cap.instructionIndex);
                        if (const auto [first, fresh] = m_firstReferenceCapture.try_emplace(reg, cap.instructionIndex); !fresh)
                            first->second = (std::min)(first->second, cap.instructionIndex);
                        // Versions whose value flows *into* an escaped cell: the first capture's version
                        // and the phi inputs feeding it. Later writes share the cell but are assignments,
                        // and later captures in the same cell only alias the binding the first one opened.
                        const auto currentCell = referenceCellClose.find(reg);
                        // a close on a `break`/`continue` path between two captures ends the cell only on that path:
                        // a capture of a value the open cell already holds aliases it
                        auto &cellVersions = referenceCellVersions[reg];
                        // so does one of a value written in another arm, where a merge joins the two with a value both arms had
                        auto &members = cellMembers[reg];
                        const bool joins = std::ranges::any_of(capturedVersions, [&](const int32_t version) { return members.contains(version); });
                        members.insert(capturedVersions.begin(), capturedVersions.end());
                        if (currentCell != referenceCellClose.end() &&
                            (currentCell->second == cellClose || joins || cellVersions.contains(cap.operands[1].ssaVersion))) {
                            if (!held)
                                cellVersions.insert(capturedVersions.begin(), capturedVersions.end());
                        } else {
                            if (held)
                                takeVersions();
                            referenceCellClose[reg] = cellClose;
                            cellVersions = {capturedVersions.begin(), capturedVersions.end()};
                            boost::unordered_flat_set<int32_t> starts{cap.operands[1].ssaVersion};
                            // `seen += 1` captured inside a loop updates the cell its header merges; that merge's
                            // entry value opened it
                            // (at O0 the write reads that merge only through temporaries, so the merge is found by its back-edge input)
                            if (const auto *captured = analyzedFunction.GetDefinition(cap.operands[1]); captured && captured->operation != LiftedOperation::PHI)
                                for (const auto &[mergeVersion, merge] : registerDefinitions(reg)) {
                                    const SSARef mergeRef{reg, mergeVersion};
                                    if (merge->operation != LiftedOperation::PHI || !capturedVersions.contains(mergeRef.version))
                                        continue;
                                    // at O0 the merge reaches the write through single-use temporaries
                                    const auto readsMerge = [&] {
                                        std::vector<const LiftedInstruction *> pending{captured};
                                        for (int steps = 0; !pending.empty() && steps < 32; ++steps) {
                                            const auto *reader = pending.back();
                                            pending.pop_back();
                                            for (size_t i = 1; i < reader->operands.size(); ++i) {
                                                const auto &read = reader->operands[i];
                                                if (read.type != LiftedOperandType::Register)
                                                    continue;
                                                if (read.value.reg == reg) {
                                                    if (read.ssaVersion == mergeRef.version)
                                                        return true;
                                                    continue;
                                                }
                                                const auto users = analyzedFunction.users.find(SSARef{static_cast<uint8_t>(read.value.reg), read.ssaVersion});
                                                const auto *temporary = analyzedFunction.GetDefinition(read);
                                                if (temporary && temporary->operation != LiftedOperation::PHI && users != analyzedFunction.users.end() &&
                                                    users->second.size() == 1)
                                                    pending.push_back(temporary);
                                            }
                                        }
                                        return false;
                                    };
                                    const auto carriesWrite = [&] {
                                        const int32_t owner = DefinitionBlock(merge);
                                        if (owner < 0)
                                            return false;
                                        const auto &header = analyzedFunction.basicBlocks[owner];
                                        if (!header.loopLatch || !header.lpHead || header.lpHead->instructionIndex > captured->instructionIndex)
                                            return false;
                                        boost::unordered_flat_set<int32_t> visited{mergeRef.version};
                                        std::vector<const LiftedInstruction *> pending{merge};
                                        while (!pending.empty()) {
                                            const auto *phi = pending.back();
                                            pending.pop_back();
                                            for (size_t input = 1; input < phi->operands.size(); ++input) {
                                                const auto &read = phi->operands[input];
                                                if (read.type != LiftedOperandType::Register)
                                                    continue;
                                                if (read.ssaVersion == cap.operands[1].ssaVersion)
                                                    return true;
                                                const auto *next = capturedVersions.contains(read.ssaVersion) ? analyzedFunction.GetDefinition(read) : nullptr;
                                                if (next && next->operation == LiftedOperation::PHI && visited.insert(read.ssaVersion).second)
                                                    pending.push_back(next);
                                            }
                                        }
                                        return false;
                                    };
                                    if (readsMerge() || carriesWrite()) {
                                        starts = {mergeRef.version};
                                        break;
                                    }
                                }
                            if (const auto *carried = carriedCell(reg, cap.instructionIndex); carried && !carried->entering.empty())
                                starts = {carried->entering.begin(), carried->entering.end()};
                            // `local c = a; a, c = f(c)`: the copy declared the local the call result then rewrites
                            const auto feeds = [&](int32_t from, int32_t to) { return std::ranges::contains(feedTargets(reg, from), to); };
                            const auto definitionOf = [&](int32_t version) -> const LiftedInstruction * {
                                const auto found = analyzedFunction.definitionMap.find(SSARef{reg, version});
                                return found == analyzedFunction.definitionMap.end() ? nullptr : found->second;
                            };
                            for (bool moved = starts.size() == 1; moved;) {
                                moved = false;
                                const int32_t start = *starts.begin();
                                const auto *startDef = definitionOf(start);
                                if (!startDef || startDef->operation == LiftedOperation::PHI)
                                    break;
                                for (const int32_t version : capturedVersions) {
                                    const auto *definition = definitionOf(version);
                                    if (version != start && definition && definition->operation != LiftedOperation::PHI &&
                                        definition->instructionIndex < startDef->instructionIndex && feeds(version, start) &&
                                        !ClosedBetween(reg, definition, startDef)) {
                                        starts = {version};
                                        moved = true;
                                        break;
                                    }
                                }
                            }
                            for (bool grew = true; grew;) {
                                grew = false;
                                for (const auto &[startVersion, startDef] : registerDefinitions(reg)) {
                                    const SSARef startRef{reg, startVersion};
                                    if (startDef->operation != LiftedOperation::PHI || !starts.contains(startRef.version))
                                        continue;
                                    const int32_t owner = DefinitionBlock(startDef);
                                    const int32_t headIndex = owner >= 0 && analyzedFunction.basicBlocks[owner].lpHead
                                                                  ? analyzedFunction.basicBlocks[owner].lpHead->instructionIndex
                                                                  : -1;
                                    for (size_t inputIndex = 1; inputIndex < startDef->operands.size(); ++inputIndex) {
                                        const auto &input = startDef->operands[inputIndex];
                                        if (input.type != LiftedOperandType::Register)
                                            continue;
                                        // only values defined before the merge enter the cell; a value produced
                                        // inside the loop travels around the back edge and is a later write
                                        const auto *inputDef = analyzedFunction.GetDefinition(input);
                                        int32_t inputAt = inputDef ? inputDef->instructionIndex : -1;
                                        // a phi has no instruction index; it sits at its merge block's head
                                        if (inputDef && inputDef->operation == LiftedOperation::PHI)
                                            if (const int32_t merge = DefinitionBlock(inputDef); merge >= 0 && analyzedFunction.basicBlocks[merge].lpHead)
                                                inputAt = analyzedFunction.basicBlocks[merge].lpHead->instructionIndex;
                                        if (!inputDef || headIndex < 0 || inputAt < headIndex)
                                            grew |= starts.insert(input.ssaVersion).second;
                                    }
                                }
                            }
                            // a phi input computed from another opening value writes the open cell
                            std::vector<int32_t> rewrites;
                            for (const int32_t version : starts)
                                if (const auto *definition = definitionOf(version); definition && definition->operation != LiftedOperation::PHI &&
                                    std::ranges::any_of(starts, [&](int32_t other) { return other != version && feeds(other, version); }))
                                    rewrites.push_back(version);
                            for (const int32_t version : rewrites)
                                starts.erase(version);
                            for (const int32_t version : starts)
                                m_referenceCaptureStarts.insert({reg, version});
                        }
                    } else {
                        m_valueCapturedValues.insert({reg, cap.operands[1].ssaVersion});
                    }
                    const bool selfCapture = reg == inst.operands[0].value.reg && cap.operands[1].ssaVersion == inst.operands[0].ssaVersion;
                    if (proto->upvalueNames.size() > capIdx) {
                        const SSARef ref{reg, cap.operands[1].ssaVersion};
                        std::string name = localName(analyzedFunction.DebugLocalName(proto->upvalueNames[capIdx]), reg);
                        const auto &captureLocals = analyzedFunction.lpLiftedFunction->lpDeserialized->locvars;
                        // a parameter an inlined body had for the variable names it only there: the local open longest is the variable
                        const LuauLocalVar *recorded = nullptr;
                        // a closure's own variable is recorded from behind its captures on
                        const int32_t opened = selfCapture ? static_cast<int32_t>(capturesEnd) : cap.instructionIndex;
                        for (const auto &local : captureLocals)
                            if (local.reg == reg && local.startpc <= opened && cap.instructionIndex < local.endpc && !local.varname.empty() &&
                                (!recorded || local.startpc < recorded->startpc || (local.startpc == recorded->startpc && local.endpc > recorded->endpc)))
                                recorded = &local;
                        // one that opened on a register another still held is that other one, also once it has closed
                        for (bool moved = recorded != nullptr; moved;) {
                            moved = false;
                            for (const auto &local : captureLocals)
                                if (local.reg == reg && !local.varname.empty() && local.startpc < recorded->startpc && recorded->startpc < local.endpc) {
                                    recorded = &local;
                                    moved = true;
                                }
                        }
                        // what the register still holds when the next local opens on it is that local's first value
                        if (mode == 0 && !selfCapture) {
                            const LuauLocalVar *next = nullptr;
                            for (const auto &local : captureLocals)
                                if (local.reg == reg && local.startpc > cap.instructionIndex && (!recorded || local.startpc >= recorded->endpc) &&
                                    !local.varname.empty() && (!next || local.startpc < next->startpc))
                                    next = &local;
                            if (next && std::ranges::none_of(registerDefinitions(reg), [&](const auto &entry) {
                                    const auto *definition = entry.second;
                                    int32_t at = definition->instructionIndex;
                                    if (definition->operation == LiftedOperation::PHI) {
                                        const int32_t owner = DefinitionBlock(definition);
                                        at = owner >= 0 && analyzedFunction.basicBlocks[owner].lpHead
                                                 ? analyzedFunction.basicBlocks[owner].lpHead->instructionIndex
                                                 : -1;
                                    }
                                    return cap.instructionIndex < at && at < next->startpc;
                                }))
                                recorded = next;
                        }
                        if (recorded)
                            name = localName(analyzedFunction.DebugLocalName(recorded->varname), reg);
                        if (const auto shared = referenceCaptureNames.find(ref); shared != referenceCaptureNames.end())
                            name = shared->second;
                        else if (
                            const auto existing = analyzedFunction.ssaOverrides.find(ref);
                            existing != analyzedFunction.ssaOverrides.end() && captureNameOwners.contains(existing->second)
                        )
                            name = existing->second;
                        else {
                            const std::string base = name;
                            // a parameter is one variable all through
                            const bool parameter = reg < analyzedFunction.lpLiftedFunction->numparams;
                            for (int suffix = 2;
                                 (captureNameOwners.contains(name) && !captureNameRoots[name].contains(VariableOf(ref)) &&
                                  !(recorded && captureNameLocals[name] == recorded) && !(parameter && captureNameOwners.at(name).regIndex == reg)) ||
                                 (suffix > 2 && m_globalNames.contains(name));
                                 ++suffix)
                                name = std::format("{}_{}", base, suffix);
                        }
                        // Shadowing scopes reuse debug names. A capture name that collides with a
                        // live local of another register would make the closure read that outer
                        // binding, so suffix it the same way the per-local naming pass does. That pass sees no constant
                        // put in a register for the capture alone, which must not go by the name of an upvalue here either.
                        const auto collidesWithLiveLocal = [&](const std::string &candidate) {
                            const auto named = [&](const auto &entry) { return entry.second == candidate; };
                            if (!recorded && reg >= analyzedFunction.lpLiftedFunction->numparams &&
                                (std::ranges::any_of(analyzedFunction.upvalueNames, named) ||
                                 std::ranges::any_of(analyzedFunction.upvalueNameOverrides, named)))
                                return true;
                            return std::ranges::any_of(captureLocals, [&](const LuauLocalVar &local) {
                                return local.reg != reg && analyzedFunction.DebugLocalName(local.varname) == candidate &&
                                       local.startpc <= inst.instructionIndex && inst.instructionIndex < local.endpc;
                            });
                        };
                        if (collidesWithLiveLocal(name)) {
                            const std::string base = name;
                            for (int suffix = 2; collidesWithLiveLocal(name) || captureNameOwners.contains(name) || (suffix > 2 && m_globalNames.contains(name)); ++suffix)
                                name = std::format("{}_{}", base, suffix);
                        }
                        if (held && (heldCell.pass != 0 || heldCell.name != name))
                            takeVersions();
                        captureNameOwners.try_emplace(name, ref);
                        captureNameLocals.try_emplace(name, recorded);
                        captureNameRoots[name].insert(VariableOf(ref));
                        if (mode == 1 && !held)
                            for (const int32_t version : capturedVersions)
                                captureNameRoots[name].insert(VariableOf(SSARef{reg, version}));
                        analyzedFunction.ssaOverrides.Set(ref, name);
                        auto &sweep = localSweeps[reg];
                        if (sweep.name != name) {
                            sweep.name = name;
                            sweep.locals.clear();
                        }
                        if (mode == 1 && !held)
                            for (const int32_t version : capturedVersions) {
                                referenceCaptureNames.try_emplace(SSARef{reg, version}, name);
                                JoinCell({reg, *capturedVersions.begin()}, {reg, version});
                            }
                        // a parameter is one local for the whole body; reads before the capture must agree
                        if (cap.operands[1].value.reg < analyzedFunction.lpLiftedFunction->lpDeserialized->numparams && IsValidLuauIdent(name))
                            analyzedFunction.SetGlobalName(cap.operands[1].value.reg, name);
                        // a range already named under this name keeps it: only a capture setting another name changes what it holds
                        if (mode == 1) {
                            const auto &locals = analyzedFunction.lpLiftedFunction->lpDeserialized->locvars;
                            for (size_t at = 0; at < locals.size(); ++at)
                                if (const auto &local = locals[at]; local.reg == cap.operands[1].value.reg && local.startpc <= static_cast<int32_t>(capturesEnd) &&
                                                                     cap.instructionIndex < local.endpc && sweep.locals.insert(at).second)
                                    for (const auto &[version, definition] : registerDefinitions(static_cast<uint8_t>(local.reg)))
                                        if (local.startpc <= definition->instructionIndex && definition->instructionIndex < local.endpc) {
                                            const SSARef value{static_cast<uint8_t>(local.reg), version};
                                            analyzedFunction.ssaOverrides.Set(value, name);
                                            captureNameRoots[name].insert(VariableOf(value));
                                        }
                        }
                        // with no debug range covering it, a later write to the cell would otherwise open a new local
                        if (mode == 1 && !held)
                            for (const int32_t version : capturedVersions) {
                                if (const auto definition = analyzedFunction.definitionMap.find(SSARef{reg, version});
                                    definition != analyzedFunction.definitionMap.end() && definition->second &&
                                    definition->second->operation != LiftedOperation::PHI && definition->second->instructionIndex > cap.instructionIndex) {
                                    m_capturedVariableWrites.insert(SSARef{reg, version});
                                    analyzedFunction.ssaOverrides.Emplace(SSARef{reg, version}, name);
                                } else if (captureLocals.empty())
                                    analyzedFunction.ssaOverrides.Emplace(SSARef{reg, version}, name);
                            }
                        if (mode == 1) {
                            heldCell.pass = 0;
                            heldCell.name = name;
                        }
                    } else if (mode == 1 && proto->upvalueNames.size() <= capIdx && reg >= analyzedFunction.lpLiftedFunction->numparams && held &&
                               heldCell.pass == 1) {
                        // every version of a held cell already holds the name a capture emplaced, so each emplace here would be a no-op
                    } else if (mode == 1 && proto->upvalueNames.size() <= capIdx && reg >= analyzedFunction.lpLiftedFunction->numparams) {
                        if (held)
                            takeVersions();
                        heldCell.pass = 1;
                        // no debug locals: every value of the captured variable is one local
                        const auto className = m_hasClasses ? HoistedClassName(analyzedFunction, SSARef{reg, cap.operands[1].ssaVersion}) : std::nullopt;
                        // `local f` declared ahead of `function f()`: the closure stored into it names it
                        std::optional<std::string> closureName;
                        for (const int32_t version : capturedVersions)
                            if (const auto definition = analyzedFunction.definitionMap.find(SSARef{reg, version});
                                definition != analyzedFunction.definitionMap.end() && definition->second &&
                                (definition->second->operation == LiftedOperation::NEWCLOSURE || definition->second->operation == LiftedOperation::DUPCLOSURE))
                                if (const auto stored = closureProto(*definition->second); stored && stored->debugName && IsValidLuauIdent(*stored->debugName)) {
                                    if (closureName && *closureName != *stored->debugName) {
                                        closureName.reset();
                                        break;
                                    }
                                    closureName = *stored->debugName;
                                }
                        // the operands computed in its register before the variable opened keep the register's name clear for it
                        int32_t opened = cap.instructionIndex;
                        for (const int32_t version : capturedVersions)
                            if (const auto definition = analyzedFunction.definitionMap.find(SSARef{reg, version});
                                definition != analyzedFunction.definitionMap.end() && definition->second &&
                                definition->second->operation != LiftedOperation::PHI)
                                opened = (std::min)(opened, definition->second->instructionIndex);
                        const auto operands = std::ranges::count_if(registerDefinitions(reg), [&](const auto &entry) {
                            const auto readers = analyzedFunction.users.find(SSARef{reg, entry.first});
                            return entry.second->operation != LiftedOperation::PHI && entry.second->instructionIndex < opened &&
                                   readers != analyzedFunction.users.end() &&
                                   std::ranges::all_of(readers->second, [&](const LiftedInstruction *reader) { return FillsFrameOf(*reader, reg); });
                        });
                        const std::string ownName =
                            className                         ? *className
                            : selfCapture && proto->debugName ? localName(*proto->debugName, reg)
                            : closureName                     ? localName(*closureName, reg)
                            : definitionCounts()[reg] - operands > static_cast<std::ptrdiff_t>(capturedVersions.size())
                                ? localName(
                                      std::format(
                                          "captured{}_{}_{}", reg, cap.operands[1].ssaVersion, analyzedFunction.lpLiftedFunction->lpDeserialized->bytecodeId
                                      ),
                                      reg
                                  )
                                : analyzedFunction.GetVarName(reg, cap.operands[1].ssaVersion);
                        // a version in two cells makes them one variable, under the name it had first
                        auto &named = cellNames[reg];
                        const auto first = std::ranges::find_if(named, [&](const auto &entry) { return capturedVersions.contains(entry.first); });
                        const std::string name = first == named.end() ? ownName : first->second;
                        boost::unordered_flat_set<std::string> joined;
                        for (const auto &[version, other] : named)
                            if (other != name && capturedVersions.contains(version))
                                joined.insert(other);
                        for (auto &[version, other] : named)
                            if (joined.contains(other)) {
                                other = name;
                                analyzedFunction.ssaOverrides.Set(SSARef{reg, version}, name);
                            }
                        for (const int32_t version : capturedVersions) {
                            const SSARef ref{reg, version};
                            JoinCell({reg, *capturedVersions.begin()}, ref);
                            named.try_emplace(version, name);
                            analyzedFunction.ssaOverrides.Emplace(ref, name);
                            // `local t = {}` overwritten before any read is the same local's declaration
                            if (const SSARef previous{reg, version - 1};
                                version > 1 && !capturedVersions.contains(version - 1) && analyzedFunction.definitionMap.contains(previous))
                                if (const auto *initial = analyzedFunction.definitionMap.at(previous);
                                    initial && initial->operation != LiftedOperation::PHI && analyzedFunction.definitionMap.contains(ref) &&
                                    BlockDominates(DefinitionBlock(initial), DefinitionBlock(analyzedFunction.definitionMap.at(ref))) &&
                                    OutlivesItsLoops(initial, DefinitionBlock(analyzedFunction.definitionMap.at(ref))) &&
                                    (!analyzedFunction.users.contains(previous) || analyzedFunction.users.at(previous).empty()))
                                    analyzedFunction.ssaOverrides.Emplace(previous, name);
                            const auto definition = analyzedFunction.definitionMap.find(ref);
                            if (definition != analyzedFunction.definitionMap.end() && definition->second &&
                                definition->second->operation != LiftedOperation::PHI && definition->second->instructionIndex > cap.instructionIndex)
                                m_capturedVariableWrites.insert(ref);
                        }
                    } else if (
                        mode == 0 && proto->upvalueNames.size() <= capIdx &&
                        cap.operands[1].value.reg >= analyzedFunction.lpLiftedFunction->lpDeserialized->numparams
                    ) {
                        // without debug names the captured local would share its register's default name with a
                        // later local reusing the slot; the hoister then merges them and a loop's closures share one variable
                        const SSARef ref{static_cast<uint8_t>(cap.operands[1].value.reg), cap.operands[1].ssaVersion};
                        const auto def = analyzedFunction.definitionMap.find(ref);
                        const bool closure = def != analyzedFunction.definitionMap.end() && def->second &&
                                             (def->second->operation == LiftedOperation::NEWCLOSURE || def->second->operation == LiftedOperation::DUPCLOSURE);
                        if (const auto className = m_hasClasses ? HoistedClassName(analyzedFunction, ref) : std::nullopt)
                            analyzedFunction.ssaOverrides.Emplace(ref, *className);
                        else if (!closure && definitionCounts()[ref.regIndex] > 1) {
                            const auto [entry, fresh] = valueCaptureNames.try_emplace(VariableOf(ref));
                            if (fresh)
                                entry->second = localName(
                                    std::format("captured{}_{}_{}", ref.regIndex, ref.version, analyzedFunction.lpLiftedFunction->lpDeserialized->bytecodeId),
                                    ref.regIndex
                                );
                            analyzedFunction.ssaOverrides.Emplace(ref, entry->second);
                        }
                    }
                }
            }
        }

        // A shuffled allocator reuses one register for unrelated lifetimes; a live merge joins versions of
        // one variable, so give each merge component its own binding instead of the base register's name.
        // Components touching a parameter's entry value keep the parameter as the merged variable, those a closure captured its name.
        if (m_registersShuffled) {
            boost::unordered_flat_map<SSARef, std::vector<SSARef>, std::hash<SSARef>> components;
            const auto addRef = [&](std::vector<SSARef> &refs, const SSARef &ref) {
                if (std::ranges::find(refs, ref) == refs.end())
                    refs.push_back(ref);
            };
            for (const auto &block : analyzedFunction.basicBlocks)
                for (const auto &phi : block.phiNodes) {
                    if (!m_livePhis.contains(&phi) || phi.operands.empty() || phi.operands[0].type != LiftedOperandType::Register)
                        continue;
                    const SSARef output{static_cast<uint8_t>(phi.operands[0].value.reg), phi.operands[0].ssaVersion};
                    const SSARef root = VariableOf(output);
                    auto &refs = components[root];
                    addRef(refs, root);
                    addRef(refs, output);
                    for (size_t k = 1; k < phi.operands.size(); ++k)
                        if (phi.operands[k].type == LiftedOperandType::Register && phi.operands[k].ssaVersion >= 0)
                            addRef(refs, SSARef{static_cast<uint8_t>(phi.operands[k].value.reg), phi.operands[k].ssaVersion});
                }
            for (const auto &[root, refs] : components) {
                const int32_t parameters = analyzedFunction.lpLiftedFunction->lpDeserialized->numparams;
                bool sharesEntryParameter = false, split = false, renamed = false;
                for (const auto &member : refs) {
                    if (member.version == 0 && member.regIndex < parameters)
                        sharesEntryParameter = true;
                    split = split || m_splitBindings.contains(member);
                    renamed = renamed || analyzedFunction.ssaOverrides.contains(member);
                }
                if (sharesEntryParameter || split || renamed)
                    continue;
                const std::string name = std::format("v{}_{}", root.regIndex, root.version);
                for (const auto &member : refs)
                    analyzedFunction.ssaOverrides.Emplace(member, name);
            }
        }

        // Debug locals name every value written inside their range. Lifted scopes are flatter than the source's, so a
        // local that overlaps a same-named local in another register (a shadow) keeps a distinct name.
        const auto &locals = analyzedFunction.lpLiftedFunction->lpDeserialized->locvars;
        analyzedFunction.debugLocalInitializers.clear();
        analyzedFunction.typedLocalInitializers.clear();
        if (const auto typedLocals = Deserializer::GetTypedLocals(analyzedFunction.lpLiftedFunction->lpDeserialized); !typedLocals.empty()) {
            std::unordered_map<uint8_t, std::vector<std::pair<int32_t, SSARef>>> writes;
            for (const auto &[ref, definition] : analyzedFunction.definitionMap)
                if (definition && definition->operation != LiftedOperation::PHI)
                    writes[ref.regIndex].emplace_back(definition->instructionIndex, ref);
            for (auto &entry : writes)
                std::ranges::sort(entry.second, {}, &std::pair<int32_t, SSARef>::first);
            for (const auto &typed : typedLocals) {
                if (typed.reg < analyzedFunction.lpLiftedFunction->numparams)
                    continue;
                // a temporary's hint opens on the instruction consuming it; a local's range opens before its initializer
                if (typed.startpc >= instrs.size())
                    continue;
                const auto &opener = instrs[typed.startpc];
                bool consumed = false;
                for (size_t operand = 0; operand < opener.operands.size() && !consumed; ++operand)
                    consumed = opener.operands[operand].type == LiftedOperandType::Register && opener.operands[operand].value.reg == typed.reg &&
                               SSABuilder::GetRegisterAccess(opener, operand) == AccessType::Read;
                if (consumed)
                    continue;
                const auto &regWrites = writes[typed.reg];
                auto first = std::ranges::lower_bound(regWrites, static_cast<int32_t>(typed.startpc), {}, &std::pair<int32_t, SSARef>::first);
                if (first == regWrites.end() || first->first >= static_cast<int32_t>(typed.endpc))
                    continue;
                // the initializer may stage its operands in the local's own register; its value is the last link of that chain
                for (auto next = std::next(first); next != regWrites.end() && next->first < static_cast<int32_t>(typed.endpc); first = next++) {
                    const auto users = analyzedFunction.users.find(first->second);
                    if (users == analyzedFunction.users.end() || users->second.size() != 1 || users->second[0]->instructionIndex != next->first)
                        break;
                }
                // `for i: number = f(x), n do`: the loop declares the variable
                const auto reader = std::find_if(instrs.begin() + first->first + 1, instrs.end(), [&](const LiftedInstruction &step) {
                    return std::ranges::any_of(step.operands, [&](const LiftedOperand &operand) {
                        return operand.type == LiftedOperandType::Register &&
                               operand.value.reg == (step.operation == LiftedOperation::FORNPREP ? typed.reg - 2 : typed.reg);
                    });
                });
                if (reader != instrs.end() && reader->operation == LiftedOperation::FORNPREP)
                    continue;
                analyzedFunction.typedLocalInitializers.emplace(std::pair{first->first, static_cast<int32_t>(typed.reg)}, typed.typeName);
                if (locals.empty())
                    analyzedFunction.debugLocalInitializers.emplace(first->first, typed.reg);
            }
        }
        if (!locals.empty()) {
            std::vector<std::string> debugNames(locals.size());
            // locvars close innermost-first; the outer local of a shadow pair keeps the plain name
            std::vector<size_t> openOrder(locals.size());
            std::iota(openOrder.begin(), openOrder.end(), size_t{0});
            std::ranges::stable_sort(openOrder, {}, [&](size_t i) { return locals[i].startpc; });
            std::unordered_map<uint8_t, std::vector<int32_t>> writesByRegister;
            for (const auto &[ref, definition] : analyzedFunction.definitionMap)
                if (definition && definition->operation != LiftedOperation::PHI)
                    writesByRegister[ref.regIndex].push_back(definition->instructionIndex);
            for (auto &entry : writesByRegister)
                std::ranges::sort(entry.second);
            // Same-register lookups below ran over every local (O(locals) each, O(locals^2) per
            // function); index once so each query only visits its register's locals.
            std::unordered_map<int32_t, std::vector<size_t>> localsByReg;
            for (size_t i = 0; i < locals.size(); ++i)
                localsByReg[locals[i].reg].push_back(i);
            // the locals each name is held by: chosen debug names so far, and parameters' own names
            boost::unordered_flat_map<std::string, std::vector<size_t>> holdersOfName;
            for (size_t j = 0; j < locals.size(); ++j)
                if (locals[j].reg < analyzedFunction.lpLiftedFunction->numparams) {
                    const auto name = analyzedFunction.DebugLocalName(locals[j].varname);
                    holdersOfName[name].push_back(j);
                    // a parameter hiding a name of the functions around goes by another
                    if (const auto own = locals[j].startpc == 0 ? analyzedFunction.GetVarName(locals[j].reg, 0) : name; own != name)
                        holdersOfName[own].push_back(j);
                }
            boost::unordered_flat_set<std::string> upvalueNamesTaken;
            for (const auto &[index, upName] : analyzedFunction.upvalueNameOverrides)
                upvalueNamesTaken.insert(upName);
            for (const auto &[index, upName] : analyzedFunction.upvalueNames)
                upvalueNamesTaken.insert(upName);
            // a value something takes before the local opens was a temporary: the local's own is not written, as when a call gives it and is dropped
            const auto takenBefore = [&](const int32_t at, const LuauLocalVar &local) {
                const auto defs = at < 0 ? m_defsByInstruction.end() : m_defsByInstruction.find(&instrs[at]);
                return defs != m_defsByInstruction.end() && std::ranges::any_of(defs->second, [&](const SSARef &ref) {
                           const auto users = ref.regIndex == local.reg ? analyzedFunction.users.find(ref) : analyzedFunction.users.end();
                           return users != analyzedFunction.users.end() && std::ranges::any_of(users->second, [&](const LiftedInstruction *user) {
                                      return user->instructionIndex > at && user->instructionIndex < local.startpc &&
                                             (user->operation == LiftedOperation::CALL || user->operation == LiftedOperation::CALLFB) &&
                                             user->operands[0].value.reg < local.reg;
                                  });
                       });
            };
            std::unordered_map<int32_t, std::vector<int32_t>> closesByRegister;
            for (const auto &local : locals)
                if (local.startpc < local.endpc)
                    closesByRegister[local.reg].push_back(local.endpc);
            for (auto &entry : closesByRegister)
                std::ranges::sort(entry.second);
            const auto lastWriteBefore = [&](const LuauLocalVar &local) {
                const auto &writes = writesByRegister[static_cast<uint8_t>(local.reg)];
                const auto position = std::ranges::lower_bound(writes, local.startpc);
                const int32_t last = position == writes.begin() ? int32_t{-1} : std::max(int32_t{-1}, *(position - 1));
                // one ahead of where an earlier local of the register closes was that local's
                const auto &closes = closesByRegister[local.reg];
                const auto closed = std::ranges::upper_bound(closes, local.startpc);
                return takenBefore(last, local) || (closed != closes.begin() && last < *(closed - 1)) ? int32_t{-1} : last;
            };
            std::unordered_map<uint8_t, std::vector<std::pair<int32_t, SSARef>>> refsByRegister;
            boost::unordered_flat_map<SSARef, int32_t, std::hash<SSARef>> firstWriteOf, lastReadOf;
            boost::unordered_flat_map<SSARef, std::vector<SSARef>, std::hash<SSARef>> valuesOf;
            for (const auto &[ref, users] : analyzedFunction.users)
                valuesOf[VariableOf(ref)].push_back(ref);
            for (const auto &[ref, definition] : analyzedFunction.definitionMap)
                if (definition && definition->operation != LiftedOperation::PHI) {
                    refsByRegister[ref.regIndex].emplace_back(definition->instructionIndex, ref);
                    const auto [first, fresh] = firstWriteOf.try_emplace(VariableOf(ref), definition->instructionIndex);
                    if (!fresh)
                        first->second = (std::min)(first->second, definition->instructionIndex);
                }
            for (auto &entry : refsByRegister)
                std::ranges::sort(entry.second, {}, &std::pair<int32_t, SSARef>::first);
            // the named value lives from its first initializer, which can precede the local's open by a whole inlined call that returns from several places
            const auto liveFrom = [&](const LuauLocalVar &local) {
                const int32_t from = lastWriteBefore(local);
                if (from < 0)
                    return local.startpc;
                const auto written = std::ranges::lower_bound(refsByRegister[static_cast<uint8_t>(local.reg)], from, {}, &std::pair<int32_t, SSARef>::first);
                return firstWriteOf.at(VariableOf(written->second));
            };
            std::optional<std::map<int32_t, DominatorInfo>> dominators;
            // a variable set on several ways is declared ahead of the branch they part at, and hides what that still reads
            std::optional<boost::unordered_flat_map<SSARef, int32_t, std::hash<SSARef>>> declaredAt;
            const auto opensAt = [&](const LuauLocalVar &local) {
                const int32_t from = liveFrom(local), last = lastWriteBefore(local);
                if (last < 0)
                    return from;
                if (!declaredAt) {
                    declaredAt.emplace();
                    dominators = AnalyzeDenominators(analyzedFunction);
                    const auto &blocks = analyzedFunction.basicBlocks;
                    for (size_t block = 0; block < blocks.size(); ++block) {
                        const auto parting = blocks[block].phiNodes.empty() ? dominators->end() : dominators->find(static_cast<int32_t>(block));
                        if (parting == dominators->end() || parting->second.idom < 0 || !blocks[parting->second.idom].lpTail)
                            continue;
                        const int32_t ahead = blocks[parting->second.idom].lpTail->instructionIndex - 1;
                        for (const auto &phi : blocks[block].phiNodes) {
                            const auto [known, fresh] =
                                declaredAt->try_emplace(VariableOf({static_cast<uint8_t>(phi.operands[0].value.reg), phi.operands[0].ssaVersion}), ahead);
                            if (!fresh)
                                known->second = (std::min)(known->second, ahead);
                        }
                    }
                }
                const auto written = std::ranges::lower_bound(refsByRegister[static_cast<uint8_t>(local.reg)], last, {}, &std::pair<int32_t, SSARef>::first);
                const auto known = declaredAt->find(VariableOf(written->second));
                return known == declaredAt->end() ? from : (std::min)(from, known->second);
            };
            // an inlined call's result stays in its local's register past the local's close, read by the call it feeds
            std::unordered_map<size_t, int32_t> liveUntilCache;
            const auto liveUntil = [&](size_t index) {
                const auto [cached, fresh] = liveUntilCache.try_emplace(index, locals[index].endpc);
                if (!fresh)
                    return cached->second;
                const auto &local = locals[index];
                const auto &refs = refsByRegister[static_cast<uint8_t>(local.reg)];
                for (auto it = std::ranges::lower_bound(refs, liveFrom(local), {}, &std::pair<int32_t, SSARef>::first);
                     it != refs.end() && it->first < static_cast<int32_t>(local.endpc); ++it) {
                    const SSARef variable = VariableOf(it->second);
                    const auto [last, unseen] = lastReadOf.try_emplace(variable, -1);
                    if (const auto values = valuesOf.find(variable); unseen && values != valuesOf.end())
                        for (const SSARef &value : values->second)
                            for (const LiftedInstruction *user : analyzedFunction.users.at(value))
                                if (user->operation != LiftedOperation::PHI)
                                    last->second = std::max(last->second, EvaluatedBy(*user));
                    cached->second = std::max(cached->second, last->second);
                }
                return cached->second;
            };
            const auto dominates = [&](int32_t ancestor, int32_t block) {
                if (ancestor < 0 || block < 0)
                    return false;
                if (!dominators)
                    dominators = AnalyzeDenominators(analyzedFunction);
                for (int32_t cursor = block; cursor >= 0;) {
                    if (cursor == ancestor)
                        return true;
                    const auto it = dominators->find(cursor);
                    if (it == dominators->end() || it->second.idom == cursor)
                        return false;
                    cursor = it->second.idom;
                }
                return false;
            };
            // Whether two locals of one name would be one variable: the later is set on several ways and so declared ahead of them, where a
            // `do` that is over has left the earlier one in view, and a closure still holds that.
            const auto runsTogether = [&](const LuauLocalVar &earlier, const LuauLocalVar &later) {
                const int32_t opens = opensAt(later), last = lastWriteBefore(later);
                if (earlier.endpc > opens || last < 0 || static_cast<size_t>(opens) >= instrs.size())
                    return false;
                const auto &writes = refsByRegister[static_cast<uint8_t>(later.reg)];
                if (!declaredAt->contains(VariableOf(std::ranges::lower_bound(writes, last, {}, &std::pair<int32_t, SSARef>::first)->second)))
                    return false;
                const auto &held = refsByRegister[static_cast<uint8_t>(earlier.reg)];
                const auto from = std::ranges::lower_bound(held, liveFrom(earlier), {}, &std::pair<int32_t, SSARef>::first);
                if (std::none_of(from, held.end(), [&](const auto &value) {
                        return value.first < static_cast<int32_t>(earlier.endpc) && m_referenceCapturedValues.contains(value.second);
                    }))
                    return false;
                const int32_t there = BlockOf(&instrs[static_cast<size_t>(from->first)]), here = BlockOf(&instrs[static_cast<size_t>(opens)]);
                return dominates(there, here) &&
                       std::ranges::all_of(m_loopsOfBlock[there], [&](const uint32_t loop) { return std::ranges::contains(m_loopsOfBlock[here], loop); });
            };
            std::unordered_map<const LuauLocalVar *, std::string> captureNames;
            for (const auto &[name, local] : captureNameLocals)
                if (local)
                    captureNames.emplace(local, name);
            for (const size_t i : openOrder) {
                Fission::CheckDecompileDeadline();
                const auto &local = locals[i];
                if (!IsValidLuauIdent(local.varname) || local.reg < analyzedFunction.lpLiftedFunction->numparams)
                    continue;
                // a move-elided inline parameter opens on a register another local still owns; it names nothing
                bool ownedByOther = false;
                if (const auto sameReg = localsByReg.find(local.reg); sameReg != localsByReg.end())
                    for (const size_t j : sameReg->second) {
                        const auto &owner = locals[j];
                        if (j != i && local.startpc < owner.endpc &&
                            (owner.startpc < local.startpc || (owner.startpc == local.startpc && local.endpc < owner.endpc))) {
                            ownedByOther = true;
                            break;
                        }
                    }
                if (ownedByOther)
                    continue;
                const std::string baseName = analyzedFunction.DebugLocalName(local.varname);
                std::string name = localName(baseName, static_cast<uint8_t>(local.reg));
                // a closure's variable goes by one name inside and out
                const auto captured = captureNames.find(&local);
                if (captured != captureNames.end())
                    name = captured->second;
                const auto shadowedBy = [&](size_t j) {
                    return (locals[j].reg != local.reg && opensAt(locals[j]) < liveUntil(i) && opensAt(local) < liveUntil(j)) || runsTogether(locals[j], local);
                };
                const auto shadows = [&](const std::string &candidate) {
                    if (!candidate.empty()) {
                        const auto holders = holdersOfName.find(candidate);
                        return holders != holdersOfName.end() && std::ranges::any_of(holders->second, shadowedBy);
                    }
                    for (size_t j = 0; j < locals.size(); ++j) {
                        // parameters are named apart from this pass, yet a same-named local still hides one
                        const bool named = debugNames[j] == candidate || (locals[j].reg < analyzedFunction.lpLiftedFunction->numparams &&
                                                                          analyzedFunction.DebugLocalName(locals[j].varname) == candidate);
                        if (named && locals[j].reg != local.reg && liveFrom(locals[j]) < liveUntil(i) && liveFrom(local) < liveUntil(j))
                            return true;
                    }
                    return false;
                };
                // A local that reuses an upvalue's name would capture the upvalue's reads; hostile debug
                // names can make the two collide, so keep them distinct.
                const auto upvalueNameTaken = [&](const std::string &candidate) { return upvalueNamesTaken.contains(candidate); };
                // the capture pass suffixes names on its own; a suffix invented here must not land on one it gave another register
                const auto capturedElsewhere = [&](const std::string &candidate) {
                    const auto owner = captureNameOwners.find(candidate);
                    return owner != captureNameOwners.end() && owner->second.regIndex != local.reg;
                };
                // nor may the name be that of a captured value no local is recorded for, set while this one lives
                const auto hidesCapture = [&](const std::string &candidate) {
                    const auto recorded = captureNameLocals.find(candidate);
                    if (!capturedElsewhere(candidate) || (recorded != captureNameLocals.end() && recorded->second))
                        return false;
                    const auto &owner = captureNameOwners.at(candidate);
                    const auto *made = analyzedFunction.GetDefinition({LiftedOperandType::Register, {owner.regIndex}, owner.version});
                    return made && made->operation != LiftedOperation::PHI && liveFrom(local) <= made->instructionIndex &&
                           made->instructionIndex < liveUntil(i);
                };
                for (int suffix = 2;
                     shadows(name) || upvalueNameTaken(name) || hidesCapture(name) || (suffix > 2 && (m_globalNames.contains(name) || capturedElsewhere(name)));
                     ++suffix)
                    name = std::format("{}_{}", baseName, suffix);
                if (captured != captureNames.end() && captured->second != name)
                    for (const auto &[ref, definition] : analyzedFunction.definitionMap)
                        if (const auto given = analyzedFunction.ssaOverrides.find(ref); given != analyzedFunction.ssaOverrides.end() &&
                                                                                        ref.regIndex == local.reg && given->second == captured->second &&
                                                                                        captureNameRoots[captured->second].contains(VariableOf(ref)))
                            analyzedFunction.ssaOverrides.Set(ref, name);
                debugNames[i] = name;
                holdersOfName[name].push_back(i);
                analyzedFunction.debugLocalNames.insert_or_assign(std::pair<int32_t, int32_t>{local.reg, local.startpc}, name);
            }
            for (size_t i = 0; i < locals.size(); ++i) {
                Fission::CheckDecompileDeadline();
                const auto &local = locals[i];
                if (debugNames[i].empty() || local.startpc <= 0 || static_cast<size_t>(local.startpc) > instrs.size())
                    continue;
                const auto &opener = instrs[local.startpc - 1];
                if (opener.operation == LiftedOperation::FORNPREP || opener.operation == LiftedOperation::FORGPREP ||
                    opener.operation == LiftedOperation::FORGPREP_NEXT || opener.operation == LiftedOperation::FORGPREP_INEXT)
                    continue;
                const int32_t last = lastWriteBefore(local);
                // a later write on one arm of a branch is the last by index but not every path's initializer
                if (last < 0 || !dominates(BlockOf(&instrs[last]), BlockOf(&opener)))
                    continue;
                // nor is a step of a loop that is over when the local opens
                const int32_t written = BlockOf(&instrs[last]);
                const int32_t opened = static_cast<size_t>(local.startpc) < instrs.size() ? BlockOf(&instrs[local.startpc]) : -1;
                // the code laid out ahead of the open need not lead to it (the call written there was inlined, and is one again)
                if (opened >= 0 && analyzedFunction.basicBlocks[opened].bType != BlockType::Dead && !dominates(written, opened))
                    continue;
                if (opened >= 0 &&
                    std::ranges::any_of(m_loopsOfBlock[written], [&](const uint32_t loop) { return !std::ranges::contains(m_loopsOfBlock[opened], loop); }))
                    continue;
                bool shadowedAtOpen = false;
                if (const auto sameReg = localsByReg.find(local.reg); sameReg != localsByReg.end())
                    for (const size_t j : sameReg->second) {
                        const auto &owner = locals[j];
                        if (j != i && owner.startpc <= last && owner.endpc > local.startpc && !owner.varname.empty()) {
                            shadowedAtOpen = true;
                            break;
                        }
                    }
                if (shadowedAtOpen)
                    continue;
                analyzedFunction.debugLocalInitializers.emplace(last, local.reg);
            }
            // each register's locals by opening, ties latest-listed first so the last one a scan meets is the first listed; with the
            // furthest close among each prefix, which ends a backward scan once nothing earlier is still open
            struct OpenOrder {
                std::vector<size_t> locals;
                std::vector<int32_t> closedBy;
            };
            std::unordered_map<int32_t, OpenOrder> opening;
            for (const auto &[reg, indices] : localsByReg) {
                auto &order = opening[reg];
                // one that opens in code nothing leads to holds no value of the rest
                std::ranges::copy_if(indices, std::back_inserter(order.locals), [&](const size_t i) {
                    const int32_t opened = static_cast<size_t>(locals[i].startpc) < instrs.size() ? BlockOf(&instrs[locals[i].startpc]) : -1;
                    return opened < 0 || analyzedFunction.basicBlocks[opened].bType != BlockType::Dead || analyzedFunction.basicBlocks[opened].bBypassed;
                });
                std::ranges::stable_sort(order.locals, [&](size_t a, size_t b) { return locals[a].startpc != locals[b].startpc ? locals[a].startpc < locals[b].startpc : a > b; });
                int32_t furthest = std::numeric_limits<int32_t>::min();
                for (const size_t i : order.locals)
                    order.closedBy.push_back(furthest = std::max(furthest, locals[i].endpc));
            }
            // the latest-opening named local of `reg` that `index` initializes and lies within; `local a, b = f(), g()` opens both
            // locals after the last initializer, so a write counts when it is the register's last before the open and no other local closes between
            const auto debugLocalAt = [&](uint8_t reg, int32_t index) -> std::optional<size_t> {
                const auto sameReg = opening.find(reg);
                if (sameReg == opening.end())
                    return std::nullopt;
                int32_t bound = std::numeric_limits<int32_t>::max();
                if (const auto writes = writesByRegister.find(reg); writes != writesByRegister.end())
                    if (const auto next = std::ranges::upper_bound(writes->second, index); next != writes->second.end())
                        bound = std::max(index + 1, *next);
                const auto &order = sameReg->second;
                std::optional<size_t> later;
                auto at = std::ranges::upper_bound(order.locals, bound, {}, [&](size_t i) { return locals[i].startpc; });
                for (size_t position = static_cast<size_t>(at - order.locals.begin()); position-- > 0;) {
                    if (order.closedBy[position] <= index)
                        break;
                    const size_t i = order.locals[position];
                    if (later && locals[i].endpc > locals[*later].startpc)
                        continue;
                    if (index < locals[i].startpc && locals[i].startpc > 0 && static_cast<size_t>(locals[i].startpc - 1) < instrs.size()) {
                        const auto &prep = instrs[locals[i].startpc - 1];
                        const bool numeric = prep.operation == LiftedOperation::FORNPREP;
                        const bool generic = prep.operation == LiftedOperation::FORGPREP || prep.operation == LiftedOperation::FORGPREP_NEXT ||
                                             prep.operation == LiftedOperation::FORGPREP_INEXT;
                        if ((numeric || generic) && !prep.operands.empty() && reg >= prep.operands[0].value.reg + (numeric ? 2 : 3))
                            continue;
                    }
                    if (debugNames[i].empty() || index >= locals[i].endpc)
                        continue;
                    const auto &closes = closesByRegister[reg];
                    const auto closed = std::ranges::upper_bound(closes, index);
                    if (locals[i].startpc <= index || closed == closes.end() || *closed > locals[i].startpc)
                        return i;
                    later = i;
                }
                return later;
            };
            const auto root = [&](const SSARef &ref) { return VariableOf(ref); };
            std::unordered_map<SSARef, std::optional<size_t>> componentLocals; // nullopt: two different locals share it
            std::unordered_set<SSARef> sharedInTurn;
            for (const auto &[ref, definition] : analyzedFunction.definitionMap) {
                Fission::CheckDecompileDeadline();
                if (definition && definition->operation != LiftedOperation::PHI && ref.regIndex >= analyzedFunction.lpLiftedFunction->numparams)
                    if (const auto local = debugLocalAt(ref.regIndex, definition->instructionIndex)) {
                        const auto [entry, inserted] = componentLocals.try_emplace(root(ref), local);
                        if (!inserted && entry->second && debugNames[*entry->second] != debugNames[*local]) {
                            entry->second.reset();
                            sharedInTurn.insert(root(ref));
                        }
                    }
            }
            // a captured cell an inlined body's local held before the one its result went to: with no merge between, each value is its own local's
            for (const auto &[ref, definition] : analyzedFunction.definitionMap)
                if (!sharedInTurn.empty() && definition && definition->operation == LiftedOperation::PHI && m_livePhis.contains(definition))
                    sharedInTurn.erase(root(ref));
            if (!sharedInTurn.empty())
                for (const auto &[ref, definition] : analyzedFunction.definitionMap)
                    if (definition && definition->operation != LiftedOperation::PHI && ref.regIndex >= analyzedFunction.lpLiftedFunction->numparams &&
                        sharedInTurn.contains(root(ref)))
                        if (const auto local = debugLocalAt(ref.regIndex, definition->instructionIndex))
                            analyzedFunction.ssaOverrides.Set(ref, debugNames[*local]);
            // a value read outside its local's scope (an inlined call's result) is not that local; constructor stores precede the open
            const auto populates = [](const LiftedInstruction &user, const SSARef &table) {
                const size_t operand = user.operation == LiftedOperation::SETLIST ? 0 : 1;
                return (user.operation == LiftedOperation::SETLIST || user.operation == LiftedOperation::SETTABLE ||
                        user.operation == LiftedOperation::SETTABLEKS || user.operation == LiftedOperation::SETTABLEN) &&
                       user.operands.size() > operand && user.operands[operand].type == LiftedOperandType::Register &&
                       user.operands[operand].value.reg == table.regIndex && user.operands[operand].ssaVersion == table.version;
            };
            // `local x = a or b` tests `a` on its way into the local
            const auto selects = [](const LiftedInstruction &user, const auto &users) {
                return (user.operation == LiftedOperation::JUMPIF || user.operation == LiftedOperation::JUMPIFNOT) &&
                       std::ranges::any_of(users, [](const LiftedInstruction *other) { return other->operation == LiftedOperation::PHI; });
            };
            for (const auto &[ref, users] : analyzedFunction.users) {
                Fission::CheckDecompileDeadline();
                if (const auto owner = componentLocals.find(root(ref)); owner != componentLocals.end() && owner->second)
                    for (const auto *user : users)
                        if (user->operation != LiftedOperation::PHI &&
                            ((user->instructionIndex < locals[*owner->second].startpc - 1 && !populates(*user, ref) && !selects(*user, users)) ||
                             user->instructionIndex >= locals[*owner->second].endpc)) {
                            owner->second.reset();
                            break;
                        }
            }
            for (const auto &[ref, definition] : analyzedFunction.definitionMap) {
                Fission::CheckDecompileDeadline();
                if (analyzedFunction.variableNames.contains(ref))
                    continue;
                const auto owner = componentLocals.find(root(ref));
                if (owner == componentLocals.end() || !owner->second)
                    continue;
                if (const auto captured = analyzedFunction.ssaOverrides.find(ref); captured != analyzedFunction.ssaOverrides.end()) {
                    if (m_valueCapturedValues.contains(ref) || m_referenceCapturedValues.contains(ref))
                        analyzedFunction.ssaOverrides.Set(ref, debugNames[*owner->second]);
                } else {
                    analyzedFunction.SetVariableName(ref.regIndex, ref.version, debugNames[*owner->second]);
                }
            }
        }
    }

    // Captured phi inputs must use the same local name as the merged upvalue.
    std::vector<SSARef> capturedNames;
    for (const auto &[ref, name] : analyzedFunction.ssaOverrides)
        if (!m_splitBindings.contains(ref))
            capturedNames.push_back(ref);
    for (size_t i = 0; i < capturedNames.size(); ++i) {
        Fission::CheckDecompileDeadline();
        const auto ref = capturedNames[i];
        const auto name = analyzedFunction.ssaOverrides.at(ref);
        if (const auto users = analyzedFunction.users.find(ref); users != analyzedFunction.users.end())
            for (const auto *user : users->second)
                if (user->operation == LiftedOperation::PHI && user->operands[0].value.reg == ref.regIndex) {
                    const auto &output = user->operands[0];
                    const SSARef outputRef{static_cast<uint8_t>(output.value.reg), output.ssaVersion};
                    if (analyzedFunction.ssaOverrides.Emplace(outputRef, name))
                        capturedNames.push_back(outputRef);
                }
        const auto def = analyzedFunction.definitionMap.find(ref);
        if (def == analyzedFunction.definitionMap.end() || def->second->operation != LiftedOperation::PHI)
            continue;
        for (size_t j = 1; j < def->second->operands.size(); ++j) {
            const auto &input = def->second->operands[j];
            if (input.type != LiftedOperandType::Register || input.value.reg != ref.regIndex)
                continue;
            const SSARef inputRef{static_cast<uint8_t>(input.value.reg), input.ssaVersion};
            if (analyzedFunction.ssaOverrides.Emplace(inputRef, name))
                capturedNames.push_back(inputRef);
        }
    }

    KeepNamesApart(analyzedFunction);

    // where each value is last read once inlined along its single readers; the walks share their tails
    constexpr int32_t onThisWalk = (std::numeric_limits<int32_t>::min)();
    boost::unordered_flat_map<SSARef, int32_t, std::hash<SSARef>> lastReads;
    std::vector<std::pair<SSARef, int32_t>> walk;
    const auto lastRead = [&](SSARef current) {
        walk.clear();
        int32_t last = -1;
        while (true) {
            const auto [known, fresh] = lastReads.try_emplace(current, onThisWalk);
            if (!fresh) {
                last = known->second;
                // every value on a cycle is read wherever the cycle reads
                if (last == onThisWalk)
                    for (size_t at = walk.size(); at-- > 0 && (last = std::max(last, walk[at].second), !(walk[at].first == current));) {
                    }
                break;
            }
            const auto users = analyzedFunction.users.find(current);
            if (users == analyzedFunction.users.end() || users->second.size() != 1) {
                walk.emplace_back(current, -1);
                break;
            }
            auto *user = users->second.front();
            walk.emplace_back(current, user->instructionIndex);
            const auto outputs = m_defsByInstruction.find(user);
            if (!ShouldInline(user) || outputs == m_defsByInstruction.end() || outputs->second.size() != 1)
                break;
            current = outputs->second.front();
        }
        for (const auto &[ref, read] : walk | std::views::reverse)
            lastReads[ref] = last = std::max(last, read);
        return last;
    };
    std::unordered_map<int32_t, std::vector<std::pair<SSARef, LiftedInstruction *>>> definitionsByRegister;
    for (const auto &[ref, definition] : analyzedFunction.definitionMap)
        if (definition && definition->operation != LiftedOperation::PHI)
            definitionsByRegister[ref.regIndex].emplace_back(ref, definition);
    for (auto &[reg, definitions] : definitionsByRegister) {
        Fission::CheckDecompileDeadline();
        if (definitions.size() < 2 || analyzedFunction.globalRegNames.contains(reg))
            continue;
        std::ranges::sort(definitions, [](const auto &left, const auto &right) { return left.second->instructionIndex < right.second->instructionIndex; });
        std::vector<size_t> nextInBlock;
        // A nested function restarts SSA numbering, so `v<reg>_<version>` can spell an enclosing
        // function's local and shadow it. Suffix until it no longer collides.
        const auto temporaryName = [&](int32_t reg, int32_t version) {
            std::string name = std::format("v{}_{}", reg, version);
            for (int suffix = 2; analyzedFunction.enclosingNames.contains(name); ++suffix)
                name = std::format("v{}_{}_{}", reg, version, suffix);
            return name;
        };
        for (size_t i = 0; i + 1 < definitions.size(); ++i) {
            const auto [ref, definition] = definitions[i];
            if (definition->operation == LiftedOperation::NAMECALL || definition->operation == LiftedOperation::NAMECALLUDATA)
                continue;
            if (analyzedFunction.ssaOverrides.contains(ref) || analyzedFunction.variableNames.contains(ref))
                continue;
            if (analyzedFunction.IsConsumedByPhi({LiftedOperandType::Register, {ref.regIndex}, ref.version}))
                continue;
            if ((definition->operation == LiftedOperation::GETIMPORT || definition->operation == LiftedOperation::GETGLOBAL) && !ShouldInline(definition)) {
                const auto users = analyzedFunction.users.find(ref);
                if (users != analyzedFunction.users.end() && std::ranges::any_of(users->second, [&](const LiftedInstruction *user) {
                        return (user->operation == LiftedOperation::CALL || user->operation == LiftedOperation::CALLFB) && !user->operands.empty() &&
                               user->operands[0].type == LiftedOperandType::Register && user->operands[0].value.reg == reg &&
                               user->operands[0].ssaVersion == ref.version;
                    }))
                    analyzedFunction.ssaOverrides.Set(ref, temporaryName(reg, ref.version));
            }
            const int32_t lastUse = std::max(definition->instructionIndex, lastRead(ref));
            const auto block = BlockOf(definition);
            if (block < 0)
                continue;
            bool overlaps = false;
            if (definitions[i + 1].second->instructionIndex < lastUse) {
                if (BlockOf(definitions[i + 1].second) == block) {
                    overlaps = true;
                } else {
                    if (nextInBlock.empty()) {
                        nextInBlock.assign(definitions.size(), definitions.size());
                        std::unordered_map<int32_t, size_t> nextByBlock;
                        for (size_t j = definitions.size(); j-- > 0;) {
                            const auto [next, inserted] = nextByBlock.try_emplace(BlockOf(definitions[j].second), j);
                            if (!inserted) {
                                nextInBlock[j] = next->second;
                                next->second = j;
                            }
                        }
                    }
                    overlaps = nextInBlock[i] < definitions.size() && definitions[nextInBlock[i]].second->instructionIndex < lastUse;
                    for (size_t j = i + 1; j < definitions.size() && !overlaps && definitions[j].second->instructionIndex < lastUse; ++j)
                        overlaps = BlockDominates(block, BlockOf(definitions[j].second));
                }
            }
            // A temporary with several readers can have one of those readers deferred past the next
            // definition of the register (the emitter may inline it into a later expression). Give the
            // two lifetimes distinct names so the deferred read cannot pick up the later value.
            // A nil write is emitted in place as a statement while a temporary's consumer can be
            // deferred into a later block, so the deferred read would see the nil. Give the two
            // lifetimes distinct names; unrelated value writes are left alone.
            const auto *nextDefinition = definitions[i + 1].second;
            const bool nextIsNilWrite = nextDefinition->operation == LiftedOperation::LOAD && nextDefinition->operands.size() > 1 &&
                                        nextDefinition->operands[1].type == LiftedOperandType::ImmediateNil;
            if (!overlaps && nextIsNilWrite && BlockOf(nextDefinition) == block) {
                const auto users = analyzedFunction.users.find(ref);
                if (users != analyzedFunction.users.end() && !users->second.empty())
                    overlaps = true;
            }
            if (overlaps)
                analyzedFunction.ssaOverrides.Set(ref, temporaryName(reg, ref.version));
        }
        // an unread definition kept as a statement (for a possible metamethod) must not overwrite a live variable of
        // the same register: give it a name of its own, the way overlapping temporaries get one
        for (const auto &[ref, definition] : definitions) {
            if (analyzedFunction.UseCount(ref) != 0 || analyzedFunction.ssaOverrides.contains(ref) || analyzedFunction.variableNames.contains(ref))
                continue;
            if (!definition || definition->operation == LiftedOperation::PHI || definition->operands.empty() ||
                definition->operands[0].type != LiftedOperandType::Register || definition->operands[0].value.reg != reg)
                continue;
            switch (definition->operation) {
            case LiftedOperation::LOAD:
                // a local's first value nothing reads stays the declaration its later assignments fill; an allocator
                // that shuffles hands the register to another
                if (!m_registersShuffled || ref.version != 1 ||
                    (definition->operands.size() > 1 && definition->operands[1].type == LiftedOperandType::ImmediateNil))
                    continue;
                break;
            case LiftedOperation::ADD:
            case LiftedOperation::SUB:
            case LiftedOperation::MUL:
            case LiftedOperation::DIV:
            case LiftedOperation::MOD:
            case LiftedOperation::POW:
            case LiftedOperation::IDIV:
            case LiftedOperation::ADDK:
            case LiftedOperation::SUBK:
            case LiftedOperation::MULK:
            case LiftedOperation::DIVK:
            case LiftedOperation::MODK:
            case LiftedOperation::POWK:
            case LiftedOperation::IDIVK:
            case LiftedOperation::SUBRK:
            case LiftedOperation::DIVRK:
            case LiftedOperation::MINUS:
            case LiftedOperation::LENGTH:
            case LiftedOperation::CONCAT:
                break;
            default:
                continue;
            }
            // `x = x op y` updates the local that already owns this register; keep it an assignment.
            bool readsOwnRegister = false;
            std::vector<const LiftedInstruction *> pending{definition};
            boost::unordered_flat_set<const LiftedInstruction *> visited;
            while (!pending.empty() && !readsOwnRegister) {
                const auto *at = pending.back();
                pending.pop_back();
                if (!at || !visited.insert(at).second)
                    continue;
                for (size_t operandIndex = 1; operandIndex < at->operands.size(); ++operandIndex) {
                    const auto &operand = at->operands[operandIndex];
                    if (operand.type != LiftedOperandType::Register)
                        continue;
                    if (operand.value.reg == reg) {
                        readsOwnRegister = true;
                        break;
                    }
                    if (const auto *input = analyzedFunction.GetDefinition(operand))
                        pending.push_back(input);
                }
            }
            if (readsOwnRegister)
                continue;
            const bool liveOther = std::ranges::any_of(definitions, [&](const auto &entry) {
                return entry.first != ref && (analyzedFunction.UseCount(entry.first) > 0 ||
                                              (entry.second && !entry.second->operands.empty() && analyzedFunction.IsConsumedByPhi(entry.second->operands[0])));
            });
            if (liveOther)
                analyzedFunction.ssaOverrides.Set(ref, temporaryName(reg, ref.version));
        }
    }

    if (!analyzedFunction.basicBlocks.empty()) {
        std::vector<std::pair<const LiftedInstruction *, const BasicBlock *>> blockHeads;
        // pre-scan: mark CALLs consumed by generic FOR loops processed so they don't double-emit.
        for (auto &b : analyzedFunction.basicBlocks) {
            Fission::CheckDecompileDeadline();
            if (b.bType != BlockType::LoopHeader)
                continue;
            auto *tail = b.lpTail;
            if (!tail)
                continue;
            LiftedOperation forOp = tail->operation;

            // FORNPREP: trace start/limit/step phis to pre-header LOADs and suppress them
            // (inlined into the for header; ShouldInline otherwise refuses phi-consumed defs).
            if (forOp == LiftedOperation::FORNPREP) {
                int32_t baseReg = tail->operands[0].value.reg;
                int32_t limitVer = -1, stepVer = -1, startVer = -1;
                if (analyzedFunction.implicitUses.contains(tail)) {
                    const auto &impl = analyzedFunction.implicitUses.at(tail);
                    if (impl.size() >= 3) {
                        limitVer = impl[0];
                        stepVer = impl[1];
                        startVer = impl[2];
                    }
                }
                auto markLoopValue = [&](int32_t r, int32_t v) {
                    if (v < 0)
                        return;
                    auto lookupDef = [&](int32_t rr, int32_t vv) -> LiftedInstruction * {
                        SSARef ref{rr, vv};
                        if (!analyzedFunction.definitionMap.contains(ref))
                            return nullptr;
                        return analyzedFunction.definitionMap.at(ref);
                    };
                    auto *def = lookupDef(r, v);
                    if (!def)
                        return;
                    const bool headerPhi = std::ranges::any_of(b.phiNodes, [&](const LiftedInstruction &phi) { return &phi == def; });
                    if (headerPhi) {
                        const int32_t entry = SoleEntryVersion(b, *def);
                        def = entry < 0 ? nullptr : lookupDef(r, entry);
                    }
                    if (def && def->operation == LiftedOperation::LOAD) {
                        m_emission.MarkEmitted(def->instructionIndex);
                        return;
                    }
                    // a computed bound (`for i = 1, #t`) read only by the loop folds into the header when
                    // nothing but constant loads separate it from FORNPREP
                    if (!def || def >= tail || def->operation == LiftedOperation::PHI || def->operation == LiftedOperation::CALL ||
                        def->operation == LiftedOperation::CALLFB || def->operation == LiftedOperation::NAMECALL ||
                        def->operation == LiftedOperation::NAMECALLUDATA || def->operation == LiftedOperation::NEWCLOSURE ||
                        def->operation == LiftedOperation::DUPCLOSURE || def->operation == LiftedOperation::GETVARARGS ||
                        def->operation == LiftedOperation::NEWTABLE || def->operation == LiftedOperation::DUPTABLE || def->operands.empty() ||
                        def->operands[0].type != LiftedOperandType::Register)
                        return;
                    if (BeginsDebugLocal(*def, def->operands[0].value.reg))
                        return;
                    // a copy folds only as a read of a live local; a copied single-use temp would be dragged into the header
                    if (def->operation == LiftedOperation::MOVE &&
                        (def->operands.size() < 2 || def->operands[1].type != LiftedOperandType::Register ||
                         (def->operands[1].value.reg >= analyzedFunction.lpLiftedFunction->lpDeserialized->numparams &&
                          analyzedFunction.GetDefinition(def->operands[1]) && analyzedFunction.IsSingleUse(def->operands[1]))))
                        return;
                    const auto users = analyzedFunction.users.find(SSARef{def->operands[0].value.reg, def->operands[0].ssaVersion});
                    if (users == analyzedFunction.users.end())
                        return;
                    for (const auto *user : users->second)
                        if (user->operation != LiftedOperation::FORNPREP && user->operation != LiftedOperation::FORNLOOP &&
                            !std::ranges::any_of(b.phiNodes, [&](const LiftedInstruction &phi) { return &phi == user; }))
                            return;
                    for (const auto *p = def + 1; p < tail; ++p) {
                        if (p->operation == LiftedOperation::NOP)
                            continue;
                        if ((p->operation != LiftedOperation::LOAD && !m_loopBoundInlined.contains(p)) || p->operands.empty() ||
                            p->operands[0].type != LiftedOperandType::Register)
                            return;
                        for (size_t i = 1; i < def->operands.size(); ++i)
                            if (def->operands[i].type == LiftedOperandType::Register && def->operands[i].value.reg == p->operands[0].value.reg)
                                return;
                    }
                    if (blockHeads.empty()) {
                        for (const auto &other : analyzedFunction.basicBlocks)
                            blockHeads.emplace_back(other.lpHead, &other);
                        std::ranges::sort(blockHeads, std::less{}, [](const auto &entry) { return entry.first; });
                    }
                    for (auto head = std::ranges::upper_bound(blockHeads, static_cast<const LiftedInstruction *>(def), std::less{},
                                                              [](const auto &entry) { return entry.first; });
                         head != blockHeads.end() && head->first <= tail; ++head)
                        if (head->second != &b)
                            return;
                    m_loopBoundInlined.insert(def);
                };
                // reverse evaluation order: a bound folds only past later bounds that already folded
                markLoopValue(baseReg + 1, stepVer);
                markLoopValue(baseReg, limitVer);
                markLoopValue(baseReg + 2, startVer);
                continue;
            }

            if (forOp != LiftedOperation::FORGPREP && forOp != LiftedOperation::FORGPREP_INEXT && forOp != LiftedOperation::FORGPREP_NEXT)
                continue;

            int32_t baseReg = tail->operands[0].value.reg;
            int32_t genVer = -1, stateVer = -1, indexVer = -1;
            if (analyzedFunction.implicitUses.contains(tail)) {
                const auto &impl = analyzedFunction.implicitUses.at(tail);
                if (impl.size() >= 3) {
                    genVer = impl[0];
                    stateVer = impl[1];
                    indexVer = impl[2];
                }
            }

            auto findDef = [&](int32_t reg, int32_t ver) -> LiftedInstruction * {
                if (ver < 0)
                    return nullptr;
                SSARef ref{reg, ver};
                if (!analyzedFunction.definitionMap.contains(ref))
                    return nullptr;
                return analyzedFunction.definitionMap.at(ref);
            };

            auto *genDef = findDef(baseReg, genVer);
            auto *stateDef = findDef(baseReg + 1, stateVer);
            auto *indexDef = findDef(baseReg + 2, indexVer);

            if (genDef && stateDef && indexDef && genDef == stateDef && stateDef == indexDef &&
                (genDef->operation == LiftedOperation::CALL || genDef->operation == LiftedOperation::CALLFB ||
                 genDef->operation == LiftedOperation::NAMECALL)) {
                m_emission.MarkEmitted(genDef->instructionIndex);
                int32_t callInfoIdx = (genDef->operation == LiftedOperation::NAMECALL) ? genDef->instructionIndex + 2 : genDef->instructionIndex;
                if (callInfoIdx < static_cast<int32_t>(analyzedFunction.lpLiftedFunction->instructions.size()))
                    m_emission.MarkEmitted(callInfoIdx);
            }
        }

        KeepOrderedCompoundAssignments();
        for (const int32_t store : m_currentFunction->IdleStates())
            m_emission.MarkEmitted(store);
        m_emission.FreezePrelift();
        boost::unordered_flat_set<uint32_t> visited;
        ast.statements = LiftControlFlow(0, InvalidBlockId, visited).Run();
        SpliceLatchCopies(ast.statements);
        StampInlineSources(ast.statements);
        if (!m_heldRegisterDefs.empty() || !m_unreadValueDefs.empty()) {
            std::unordered_map<int32_t, std::string> held, unread;
            for (const auto *def : m_heldRegisterDefs)
                held.emplace(def->instructionIndex, ResolveVariableName(def->operands[0]));
            for (const auto *def : m_unreadValueDefs)
                unread.emplace(def->instructionIndex, ResolveVariableName(def->operands[0]));
            // std::function: Linux clang crashes in codegen on a deducing-this lambda here
            std::function<void(std::vector<std::shared_ptr<Statement>> &)> mark = [&](std::vector<std::shared_ptr<Statement>> &body) -> void {
                for (const auto &statement : body) {
                    if (const auto declaration = NodeCast<VariableDeclarationNode>(statement)) {
                        if (const auto identifier = NodeCast<IdentifierExpressionNode>(declaration->identifier);
                            identifier && identifier->identifier && held.contains(declaration->originPc) &&
                            held.at(declaration->originPc) == identifier->identifier->name) {
                            identifier->identifier->bHeldRegister = true;
                            declaration->bRetain = !declaration->value && m_keepUnreadLocals;
                        } else if (
                            identifier && identifier->identifier && unread.contains(declaration->originPc) &&
                            unread.at(declaration->originPc) == identifier->identifier->name
                        )
                            declaration->bRetain = true;
                    }
                    if (const auto expression = NodeCast<ExpressionStatementNode>(statement); expression && held.contains(expression->originPc))
                        if (const auto call = NodeCast<CallExpressionNode>(expression->expression); call && call->bIsLocalDeclaration && call->rets.size() == 1)
                            if (const auto identifier = NodeCast<IdentifierExpressionNode>(call->rets.front());
                                identifier && identifier->identifier && held.at(expression->originPc) == identifier->identifier->name)
                                identifier->identifier->bHeldRegister = true;
                    ForEachChildBlock(statement, mark);
                }
            };
            mark(ast.statements);
        }
        std::vector<std::shared_ptr<Statement>> sharedDeclarations;
        std::unordered_set<int32_t> insertedShared;
        for (const auto &instruction : analyzedFunction.lpLiftedFunction->instructions)
            if (instruction.operation == LiftedOperation::DUPCLOSURE && instruction.operands.size() > 1) {
                const int32_t constantIndex = instruction.operands[1].value.imm.k;
                if (!insertedShared.insert(constantIndex).second)
                    continue;
                auto &shared = m_sharedClosures[constantIndex];
                if (shared.declaration) {
                    sharedDeclarations.push_back(std::move(shared.declaration));
                } else if (!shared.name.empty() && !shared.captures.empty() && shared.sameCaptures) {
                    sharedDeclarations.push_back(Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(shared.name)));
                }
            }
        ast.statements.insert(ast.statements.begin(), sharedDeclarations.begin(), sharedDeclarations.end());
        // Declarations follow registers, so a prefixed name given to a later version of an already-declared register is only ever
        // assigned; without a binding of its own it would write a global.
        for (const auto &[renamed, original] : analyzedFunction.prefixedLocalRenames) {
            bool declared = false, assigned = false;
            ScanBinding(ast.statements, renamed, declared, assigned);
            if (assigned && !declared)
                ast.statements.insert(ast.statements.begin(), Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(renamed)));
        }
        Explain("function {}: control-flow lift produced {} top-level statements", m_debugFunction, ast.statements.size());

        std::string ttinfo = "Unavailable";

        if (analyzedFunction.lpLiftedFunction->lpDeserialized->typeinfo.size() != 0) {
            ttinfo = "Available";
        }

        auto s = std::format(
            R"(
    Fission ~~ Function Information:
        ~ Upvalue Count: {}
        ~ Argument Count: {}
        ~ Debug Name: {}
        ~ Bytecode ID: {}
        ~ Registers Used: R0-R{}
        ~ Type Information: {}
)",
            analyzedFunction.lpLiftedFunction->lpDeserialized->nups, analyzedFunction.lpLiftedFunction->lpDeserialized->numparams,
            analyzedFunction.lpLiftedFunction->lpDeserialized->debugName.value_or("anon/no name"),
            analyzedFunction.lpLiftedFunction->lpDeserialized->bytecodeId, analyzedFunction.lpLiftedFunction->lpDeserialized->maxstacksize - 1, ttinfo
        );

        if (analyzedFunction.lpLiftedFunction->lpDeserialized->bIsMain) {
            s = std::format(
                "\n    Decompiled with the Fission decompiler for RbxCli\n    Bytecode Version: '{}'\n    Type Version: {}",
                analyzedFunction.lpLiftedFunction->lpDeserialized->uBytecodeVersion, analyzedFunction.lpLiftedFunction->lpDeserialized->uTypeVersion
            );
        }

        for (const auto &name : analyzedFunction.namesFromUpvalues)
            ast.statements.insert(
                ast.statements.begin(),
                Fission::MakeShared<CommentNode>(std::format("Fission: INFO: Name '{}' propagated from upvalue names.", name), true, true)
            );

        for (const auto &renamed : analyzedFunction.disambiguatedNames) {
            if (AnalyzedFunction::IsAutoNameShaped(renamed.second))
                continue;
            ast.statements.insert(
                ast.statements.begin(),
                Fission::MakeShared<CommentNode>(
                    std::format("Fission: INFO: binding '{}' has been suffixed to avoid shadowing an existing, upper scope variable.", renamed.first), true,
                    true
                )
            );
        }

        for (const auto &renamed : analyzedFunction.prefixedLocalRenames)
            ast.statements.insert(
                ast.statements.begin(),
                Fission::MakeShared<CommentNode>(
                    std::format(
                        "Fission: INFO: local '{}' was prefixed (from '{}') to avoid overwriting a global of the same name.", renamed.first, renamed.second
                    ),
                    true, true
                )
            );

        if (analyzedFunction.lpLiftedFunction->lpDeserialized->bIsMain && m_inlineSources && !m_inlineSources->hasLineInfo &&
            m_inlineSources->sources.size() > 1)
            ast.statements.insert(
                ast.statements.begin(),
                Fission::MakeShared<CommentNode>(
                    "Fission: INFO: no line info (debug level 0); calls the compiler inlined at O2 cannot be located and stay expanded in place.", true, true
                )
            );

        // The main banner stays; the per-function info block is informational.
        ast.statements.insert(ast.statements.begin(), Fission::MakeShared<CommentNode>(s, true, !analyzedFunction.lpLiftedFunction->lpDeserialized->bIsMain));
    }

    return ast;
}

void ASTLifter::ExplainKeep(
    const LiftedInstruction *definition, std::string_view reason, const LiftedInstruction *consumer, const LiftedInstruction *barrier
) const {
    if (!m_debugNotes || !m_debugNotes->Enabled() || !definition)
        return;
    const int blockId = BlockOf(definition);
    if (blockId < 0 || static_cast<size_t>(blockId) >= m_currentFunction->basicBlocks.size())
        return;
    auto message = std::format("keep _{} {}", definition->instructionIndex, OperationToString(definition->operation));
    if (const auto defs = m_defsByInstruction.find(definition); defs != m_defsByInstruction.end() && !defs->second.empty()) {
        const auto first = std::min_element(defs->second.begin(), defs->second.end(), [](const SSARef &a, const SSARef &b) {
            return a.regIndex < b.regIndex || (a.regIndex == b.regIndex && a.version < b.version);
        });
        message += std::format(" R{}#{}", first->regIndex, first->version);
        if (defs->second.size() > 1)
            message += std::format(" (+{} definitions)", defs->second.size() - 1);
    }
    if (consumer && consumer->operation == LiftedOperation::PHI)
        message += std::format(" before phi in B{}", BlockOf(consumer));
    else if (consumer)
        message += std::format(" before _{} in B{}", consumer->instructionIndex, BlockOf(consumer));
    if (barrier)
        message += std::format("; barrier _{} {}", barrier->instructionIndex, OperationToString(barrier->operation));
    message += std::format(": {}", reason);
    Explain(m_currentFunction->basicBlocks[blockId], "{}", message);
}

// Lines from the code ending with the instruction at `last` to the code behind it; -1 when unknown.
int32_t ASTLifter::LinesBehind(int32_t last) const {
    const auto &lifted = *m_currentFunction->lpLiftedFunction;
    const auto &code = lifted.instructions;
    const auto count = static_cast<int32_t>(code.size());
    const auto lineOf = [&](int32_t pc) { return lifted.lpDeserialized->LineAt(pc).value_or(-1); };
    int32_t next = last + 1;
    while (next < count && code[next].operation == LiftedOperation::NOP && lineOf(next) == lineOf(last))
        ++next;
    if (last < 0 || next >= count)
        return -1;
    const auto origin = [&](int32_t pc) { return static_cast<size_t>(pc) < lifted.inlineOrigin.size() ? lifted.inlineOrigin[pc] : -1; };
    if (origin(last) != origin(next))
        return -1;
    // the end of a statement over several lines can carry its first line
    const int32_t closing = lineOf(last);
    int32_t line = closing;
    for (int32_t pc = last; pc >= 0 && last - pc < 64 && lineOf(pc) >= closing; --pc) {
        if (code[pc].operation == LiftedOperation::NEWCLOSURE || code[pc].operation == LiftedOperation::DUPCLOSURE)
            return -1;
        line = (std::max)(line, lineOf(pc));
    }
    const int32_t behind = lineOf(next);
    return closing >= 0 && behind >= line ? behind - line : -1;
}

// `arm`: lifted from the block `armId`, and laid out ahead of the block `nextId`
void ASTLifter::StampArm(const std::shared_ptr<BlockStatementNode> &arm, uint32_t armId, uint32_t nextId) const {
    const auto &blocks = m_currentFunction->basicBlocks;
    if (!arm || armId >= blocks.size() || nextId >= blocks.size() || !blocks[armId].lpHead || !blocks[nextId].lpHead)
        return;
    const auto &lifted = *m_currentFunction->lpLiftedFunction;
    const int32_t head = blocks[armId].lpHead->instructionIndex, next = blocks[nextId].lpHead->instructionIndex;
    // threading may have emptied the jump, which keeps its line
    const int32_t last = next - 1;
    if (last < head)
        return;
    arm->linesBehind = LinesBehind(last);
    const auto operation = lifted.instructions[last].operation;
    arm->bWroteJump = (operation == LiftedOperation::JUMP || operation == LiftedOperation::NOP) && last > head && arm->linesBehind > 0 &&
                      lifted.lpDeserialized->LineAt(last).value_or(-1) > lifted.lpDeserialized->LineAt(last - 1).value_or(-1);
}

std::shared_ptr<Expression> ASTLifter::LiftCondition(const LiftedInstruction *inst) {
    if (!inst)
        throw Fission::DecompilerError("a branch without a test has no condition");
    auto test = LiftTest(inst);
    test->linesBehind = LinesBehind(inst->instructionIndex);
    if (const auto operand = Fission::Conditions::NotOperand(test))
        operand->linesBehind = test->linesBehind;
    return test;
}

std::shared_ptr<Expression> ASTLifter::LiftTest(const LiftedInstruction *inst) {

    // The compiler canonicalizes `a > b` to LT(b, a), losing source operand order. When both
    // operands inline effectful defs, emitting them re-swapped changes evaluation (and first-error)
    // order at recompile. If the defs' instruction order says operand[0] was evaluated AFTER
    // operand[2], restore source order by emitting the mirrored operator with swapped operands.
    const auto liftComparison = [&](const char *op, const char *mirrored) -> std::shared_ptr<Expression> {
        const auto &a = inst->operands[0], &b = inst->operands[2];
        if (a.type == LiftedOperandType::Register && b.type == LiftedOperandType::Register) {
            const auto *da = m_currentFunction->GetDefinition(a);
            const auto *db = m_currentFunction->GetDefinition(b);
            // a merged value is complete where its merge block starts
            const auto evaluatedAt = [&](const LiftedInstruction *definition) {
                if (definition->operation != LiftedOperation::PHI)
                    return definition->instructionIndex;
                const int32_t merge = DefinitionBlock(definition);
                return merge >= 0 && m_currentFunction->basicBlocks[merge].lpHead ? m_currentFunction->basicBlocks[merge].lpHead->instructionIndex : -1;
            };
            // a loop's control variables are named locals, read wherever the compare stands
            const auto loopVariable = [&](const LiftedInstruction *definition) {
                switch (definition->operation) {
                case LiftedOperation::PHI: {
                    const int32_t header = DefinitionBlock(definition);
                    return header >= 0 && m_currentFunction->basicBlocks[header].bType == BlockType::LoopHeader;
                }
                case LiftedOperation::FORNPREP:
                case LiftedOperation::FORNLOOP:
                case LiftedOperation::FORGPREP:
                case LiftedOperation::FORGPREP_NEXT:
                case LiftedOperation::FORGPREP_INEXT:
                case LiftedOperation::FORGLOOP:
                    return true;
                default:
                    return false;
                }
            };
            const auto standsHere = [&](const LiftedInstruction *definition) {
                return ShouldInline(definition) || m_deferToConditionInline.contains(definition);
            };
            if (da && db && evaluatedAt(da) > evaluatedAt(db) && standsHere(da) && standsHere(db) && !loopVariable(da) && !loopVariable(db)) {
                auto left = LiftExpression(b);
                auto right = LiftExpression(a);
                // `__eq` takes its operands in order, and a local is read wherever the compare stands
                if (std::string_view(op) == mirrored && NodeCast<IdentifierExpressionNode>(left))
                    std::swap(left, right);
                return Fission::MakeShared<BinaryExpressionNode>(mirrored, left, right);
            }
        }
        auto left = LiftExpression(a);
        auto right = LiftExpression(b);
        // `x > 3` lowers to LT(3, x); a literal has no evaluation order, so read it back variable-first
        const bool pureLiteral = NodeCast<LiteralNode>(left) && !AsLiteral<TableLiteralNode>(left) && !AsLiteral<VectorNode>(left);
        // `x > t.k` lowers to LT(t.k, x) as `t.k < x` does; a program names the variable first and what it is measured against second
        const auto reads = [&](const LiftedOperand &operand) {
            const auto *definition = operand.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(operand) : nullptr;
            return definition && definition->operation != LiftedOperation::PHI && ShouldInline(definition) ? definition : nullptr;
        };
        if (const auto *measure = std::string_view(op) != mirrored ? reads(a) : nullptr; measure && !reads(b) && NodeCast<IdentifierExpressionNode>(right))
            switch (measure->operation) {
            case LiftedOperation::GETUPVAL:
            case LiftedOperation::GETGLOBAL:
            case LiftedOperation::GETIMPORT:
            case LiftedOperation::GETTABLE:
            case LiftedOperation::GETTABLEKS:
            case LiftedOperation::GETTABLEN:
            case LiftedOperation::LENGTH:
            case LiftedOperation::MINUS:
            case LiftedOperation::ADD:
            case LiftedOperation::SUB:
            case LiftedOperation::MUL:
            case LiftedOperation::DIV:
            case LiftedOperation::MOD:
            case LiftedOperation::POW:
            case LiftedOperation::IDIV:
            case LiftedOperation::ADDK:
            case LiftedOperation::SUBK:
            case LiftedOperation::MULK:
            case LiftedOperation::DIVK:
            case LiftedOperation::MODK:
            case LiftedOperation::POWK:
            case LiftedOperation::IDIVK:
            case LiftedOperation::SUBRK:
            case LiftedOperation::DIVRK:
                return Fission::MakeShared<BinaryExpressionNode>(mirrored, right, left);
            default:
                break;
            }
        // of two locals, the younger is what is measured; two values only this test reads stand in it as they were computed
        const auto readHere = [&](const LiftedOperand &operand) {
            const auto fills = [&](const LiftedInstruction &store) {
                const size_t table = store.operation == LiftedOperation::SETLIST ? 0 : 1;
                return (store.operation == LiftedOperation::SETLIST || store.operation == LiftedOperation::SETTABLE ||
                        store.operation == LiftedOperation::SETTABLEKS || store.operation == LiftedOperation::SETTABLEN) &&
                       store.operands[table].value.reg == operand.value.reg && store.operands[table].ssaVersion == operand.ssaVersion;
            };
            const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(operand.value.reg), operand.ssaVersion});
            return users != m_currentFunction->users.end() &&
                   std::ranges::all_of(users->second, [&](const LiftedInstruction *user) { return user == inst || fills(*user); });
        };
        if (std::string_view(op) != mirrored && a.type == LiftedOperandType::Register && b.type == LiftedOperandType::Register && !reads(a) && !reads(b) &&
            !(readHere(a) && readHere(b)) && a.value.reg < b.value.reg && b.value.reg >= m_currentFunction->lpLiftedFunction->lpDeserialized->numparams &&
            NodeCast<IdentifierExpressionNode>(left) && NodeCast<IdentifierExpressionNode>(right))
            return Fission::MakeShared<BinaryExpressionNode>(mirrored, right, left);
        if (std::string_view(op) != mirrored && pureLiteral && !NodeCast<LiteralNode>(right))
            return Fission::MakeShared<BinaryExpressionNode>(mirrored, right, left);
        return Fission::MakeShared<BinaryExpressionNode>(op, left, right);
    };

    // negated relational branches (JUMPIFNOTLT/LE) mean "jump if NOT (a </<= b)". Their faithful
    // condition is `not (a < b)`, not the algebraically-flipped `a >= b`: the two agree on ordinary
    // numbers but differ on NaN and, when the compare raises on mismatched types, `a >= b` fires a
    // different "attempt to compare" error (operator + operand order change). Keep the exact compare
    // and negate it. (`==`/`~=` are exact negations, so those flip directly.)
    const auto notWrap = [](std::shared_ptr<Expression> e) -> std::shared_ptr<Expression> {
        return Fission::MakeShared<UnaryExpressionNode>("not ", std::move(e));
    };

    switch (inst->operation) {
    case LiftedOperation::JUMPIFNOTEQ:
        return liftComparison("~=", "~=");
    case LiftedOperation::JUMPIFEQ:
        return liftComparison("==", "==");
    case LiftedOperation::JUMPIFLT:
        return liftComparison("<", ">");
    case LiftedOperation::JUMPIFNOTLT:
        return notWrap(liftComparison("<", ">"));
    case LiftedOperation::JUMPIFLE:
        return liftComparison("<=", ">=");
    case LiftedOperation::JUMPIFNOTLE:
        return notWrap(liftComparison("<=", ">="));
    case LiftedOperation::JUMPIF:
        return LiftExpression(inst->operands[0]);
    case LiftedOperation::JUMPIFNOT:
        return Fission::MakeShared<UnaryExpressionNode>("not ", LiftExpression(inst->operands[0]));
    case LiftedOperation::JUMPXEQK:
        return Fission::MakeShared<BinaryExpressionNode>(inst->operands[3].value.imm.b ? "~=" : "==", LiftExpression(inst->operands[0]), LiftExpression(inst->operands[2]));
    default:
        throw Fission::DecompilerError(std::format("_{} {} is no branch with a condition", inst->instructionIndex, OperationToString(inst->operation)));
    }
}

// FORxLOOP exits through its forward successor; the other edge returns to the loop header or body.
static boost::unordered_flat_set<uint32_t> NaturalLoopBlocks(const std::vector<BasicBlock> &blocks, uint32_t headerId, uint32_t latchId) {
    boost::unordered_flat_set<uint32_t> members{headerId, latchId};
    std::vector<uint32_t> pending{latchId};
    while (!pending.empty()) {
        const uint32_t at = pending.back();
        pending.pop_back();
        if (at == headerId)
            continue;
        for (const auto pred : blocks[at].predecessors)
            if (pred < blocks.size() && members.insert(pred).second)
                pending.push_back(pred);
    }
    return members;
}

// which of R(base)..R(base+2) an instruction in the loop body (header and latch excluded) writes
static std::array<bool, 3> LoopControlWrites(const std::vector<BasicBlock> &blocks, const boost::unordered_flat_set<uint32_t> &members, uint32_t headerId,
                                             uint32_t latchId, int base) {
    std::array<bool, 3> written{};
    for (const uint32_t b : members) {
        if (b == headerId || b == latchId || !blocks[b].lpHead || !blocks[b].lpTail)
            continue;
        for (const auto *inst = blocks[b].lpHead; inst <= blocks[b].lpTail; ++inst)
            if (!inst->operands.empty() && inst->operands[0].type == LiftedOperandType::Register && inst->operands[0].value.reg >= base &&
                inst->operands[0].value.reg <= base + 2 && SSABuilder::GetRegisterAccess(*inst, 0) == AccessType::Write)
                written[inst->operands[0].value.reg - base] = true;
    }
    return written;
}

void ASTLifter::NameLoopControlVersions(const boost::unordered_flat_set<uint32_t> &loopBlocks, int base, const std::array<std::string, 3> &names) {
    auto definedInLoop = [&](const LiftedOperand &op) {
        const auto *def = m_currentFunction->GetDefinition(op);
        const int32_t b = def ? DefinitionBlock(def) : -1;
        return b >= 0 && loopBlocks.contains(static_cast<uint32_t>(b));
    };
    auto nameOperand = [&](const LiftedOperand &op) {
        if (op.type == LiftedOperandType::Register && op.value.reg >= base && op.value.reg <= base + 2 && definedInLoop(op))
            m_currentFunction->SetVariableName(op.value.reg, op.ssaVersion, names[op.value.reg - base]);
    };
    for (const uint32_t b : loopBlocks) {
        const auto &loopBlock = m_currentFunction->basicBlocks[b];
        for (const auto &phi : loopBlock.phiNodes)
            for (const auto &op : phi.operands)
                nameOperand(op);
        if (loopBlock.lpHead && loopBlock.lpTail)
            for (const auto *inst = loopBlock.lpHead; inst <= loopBlock.lpTail; ++inst)
                for (const auto &op : inst->operands)
                    nameOperand(op);
    }
}

static uint32_t ResolveLoopExitFromLatch(const std::vector<BasicBlock> &blocks, uint32_t latchId, uint32_t headerId) {
    if (latchId >= blocks.size())
        return InvalidBlockId;
    const BasicBlock &latch = blocks[latchId];
    const int latchEnd = latch.lpTail ? latch.lpTail->instructionIndex : -1;
    uint32_t firstNonHeader = InvalidBlockId;
    for (uint32_t succ : latch.successors) {
        if (succ == headerId || succ >= blocks.size())
            continue;
        if (firstNonHeader == InvalidBlockId)
            firstNonHeader = succ;
        const BasicBlock &sb = blocks[succ];
        if (sb.lpHead && sb.lpHead->instructionIndex > latchEnd)
            return succ; // forward fall-through == loop exit
    }
    return firstNonHeader;
}

uint32_t ASTLifter::LoopToOpen(uint32_t blockId) const {
    const auto &table = m_currentFunction->loopTable;
    uint32_t outermost = Fission::LoopTable::kNone;
    for (uint32_t at = table.LoopOf(blockId); at != Fission::LoopTable::kNone && table.loops[at].header == blockId && !std::ranges::contains(m_openLoops, at);
         at = table.loops[at].parent.value_or(Fission::LoopTable::kNone))
        outermost = at;
    return outermost;
}

bool ASTLifter::Branches(uint32_t blockId) const {
    const auto &block = m_currentFunction->basicBlocks[blockId];
    if (block.bTerminator != BlockTerminator::Conditional || !block.ifStatementTrue || !block.ifStatementFalse)
        return false;
    const auto &loops = m_currentFunction->loopTable.loops;
    return block.bType == BlockType::IfHeader ||
           (std::ranges::any_of(m_openLoops, [&](uint32_t loop) { return loops[loop].header == blockId && !loops[loop].IsCounted(); }) &&
            std::ranges::none_of(m_openLoops, [&](uint32_t loop) {
                return loops[loop].kind == Fission::LoopInfo::Kind::Repeat && std::ranges::contains(loops[loop].tests, blockId);
            }));
}

bool ASTLifter::IsNameTaken(const std::string &name) const {
    const auto named = [&](const auto &names) { return std::ranges::any_of(names, [&](const auto &item) { return item.second == name; }); };
    const auto &deserialized = *m_currentFunction->lpLiftedFunction->lpDeserialized;
    return m_currentFunction->enclosingNames.contains(name) || named(m_currentFunction->variableNames) || m_currentFunction->ssaOverrides.Holds(name) ||
           named(m_currentFunction->globalRegNames) || named(m_currentFunction->upvalueNames) ||
           std::ranges::any_of(deserialized.locvars, [&](const auto &local) { return local.varname == name; }) ||
           std::ranges::any_of(deserialized.constants, [&](const auto &constant) {
               return constant.kType == LUA_TSTRING && std::get<std::string>(constant.constantData) == name;
           });
}

bool ASTLifter::LeaveSeveralLoops(uint32_t to, std::vector<std::shared_ptr<Statement>> &nodes) {
    const auto &table = m_currentFunction->loopTable;
    if (m_openLoops.size() < 2 || table.Contains(m_openLoops.back(), to))
        return false;
    for (size_t level = m_openLoops.size() - 1; level-- > 0;) {
        const uint32_t around = m_openLoops[level];
        const bool leaves = table.loops[around].follow == to;
        if (!leaves && to != table.loops[around].header && table.RoleOf(around, to) != Fission::EdgeRole::Continue)
            continue;
        auto leave = std::ranges::find_if(m_leaves, [&](const LoopLeave &known) { return known.target == to && known.level == level; });
        if (leave == m_leaves.end()) {
            std::string flag = std::format("__fission_leave_{}", to);
            for (int suffix = 2; IsNameTaken(flag); ++suffix)
                flag = std::format("__fission_leave_{}_{}", to, suffix);
            leave = m_leaves.insert(leave, LoopLeave{to, level, !leaves, std::move(flag)});
        }
        nodes.push_back(Fission::MakeShared<AssignmentStatementNode>(
            Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(leave->flag)), Fission::MakeShared<BooleanLiteralNode>(true)
        ));
        nodes.push_back(Fission::MakeShared<BreakStatementNode>());
        return true;
    }
    return false;
}

std::vector<const LiftedInstruction *> ASTLifter::ReadersPast(const SSARef &value, const Fission::LoopInfo &loop) {
    std::vector<const LiftedInstruction *> readers;
    if (const auto users = m_currentFunction->users.find(value); users != m_currentFunction->users.end())
        for (const auto *user : users->second)
            if (const int32_t at = DefinitionBlock(user);
                at >= 0 && ((loop.follow && BlockDominates(static_cast<int32_t>(*loop.follow), at)) || !BlockDominates(static_cast<int32_t>(loop.header), at)))
                readers.push_back(user);
    return readers;
}

// whether the value comes round to the head of a loop around this one: its variable is there ahead of both
bool ASTLifter::ComesRound(const SSARef &value, const Fission::LoopInfo &loop) {
    const auto header = static_cast<int32_t>(loop.header);
    boost::unordered_flat_set<int32_t> seen{value.version};
    std::vector<int32_t> pending{value.version};
    while (!pending.empty()) {
        const auto readers = m_currentFunction->users.find(SSARef{value.regIndex, pending.back()});
        pending.pop_back();
        if (readers == m_currentFunction->users.end())
            continue;
        for (const auto *reader : readers->second) {
            if (reader->operation != LiftedOperation::PHI || !m_livePhis.contains(reader) || !seen.insert(reader->operands[0].ssaVersion).second)
                continue;
            if (const int32_t at = DefinitionBlock(reader); at >= 0 && at != header && BlockDominates(at, header))
                return true;
            pending.push_back(reader->operands[0].ssaVersion);
        }
    }
    return false;
}

std::optional<int32_t> ASTLifter::VersionAhead(const Fission::LoopInfo &loop, uint8_t reg) {
    for (const auto &phi : m_currentFunction->basicBlocks[loop.header].phiNodes)
        if (phi.operands[0].value.reg == reg)
            return phi.operands[0].ssaVersion;
    EnsureDominatorIntervals();
    if (const auto above = m_dominators->find(static_cast<int32_t>(loop.header)); above != m_dominators->end() && above->second.idom >= 0)
        return ReachingVersion({reg, INT32_MAX}, above->second.idom);
    return std::nullopt;
}

std::set<std::string> ASTLifter::CarriedIntoTests(const Fission::LoopInfo &loop) {
    const auto &blocks = m_currentFunction->basicBlocks;
    std::set<std::string> names;
    std::vector<const LiftedInstruction *> pending;
    for (const uint32_t id : loop.tests)
        pending.push_back(blocks[id].lpTail);
    boost::unordered_flat_set<const LiftedInstruction *> seen(pending.begin(), pending.end());
    while (!pending.empty()) {
        const auto *reader = pending.back();
        pending.pop_back();
        for (const auto &operand : reader->operands) {
            const auto *made = operand.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(operand) : nullptr;
            if (operand.type != LiftedOperandType::Register || made == reader)
                continue;
            const SSARef value{static_cast<uint8_t>(operand.value.reg), operand.ssaVersion};
            if (made && made->operation != LiftedOperation::PHI && ShouldInline(made)) {
                if (seen.insert(made).second)
                    pending.push_back(made);
            } else if (JoinsValueFromElsewhere(value, static_cast<int32_t>(loop.header), blocks[loop.header].lpHead->instructionIndex))
                names.insert(m_currentFunction->GetVarName(value.regIndex, value.version));
        }
    }
    return names;
}

bool ASTLifter::MadeAhead(const Fission::LoopInfo &loop, const SSARef &value) {
    const auto header = static_cast<int32_t>(loop.header);
    const auto outside = [&](const LiftedInstruction *definition) { return definition && !BlockDominates(header, DefinitionBlock(definition)); };
    const auto *made = m_currentFunction->GetDefinition({LiftedOperandType::Register, {value.regIndex}, value.version});
    return outside(made) || (made && made->operation == LiftedOperation::PHI && DefinitionBlock(made) == header &&
                             std::any_of(made->operands.begin() + 1, made->operands.end(), [&](const LiftedOperand &input) {
                                 return input.type == LiftedOperandType::Register && outside(m_currentFunction->GetDefinition(input));
                             }));
}

void ASTLifter::DeclareOutliving(uint32_t index, std::vector<std::shared_ptr<Statement>> &nodes) {
    if (m_currentFunction->selectorsFrom == 0)
        return;
    const auto &blocks = m_currentFunction->basicBlocks;
    const auto &loop = m_currentFunction->loopTable.loops[index];
    auto &names = m_outliving[index];
    names.clear();
    const auto members = NaturalLoopBlocks(blocks, loop.header, loop.latch);
    const auto &stream = m_currentFunction->lpLiftedFunction->instructions;
    const int32_t last = blocks[loop.latch].lpTail ? blocks[loop.latch].lpTail->instructionIndex : -1;
    const int32_t passEnd = loop.follow && blocks[*loop.follow].lpHead ? PrunedJumpBack(last, blocks[*loop.follow].lpHead->instructionIndex) : last;
    // code no block holds any more belongs to the block it runs into
    const auto inPass = [&](int32_t pc) {
        if (last < pc && pc <= passEnd)
            return true;
        for (auto at = static_cast<size_t>(pc); at < stream.size(); ++at)
            if (const int32_t id = BlockOf(&stream[at]); id >= 0 && blocks[id].bType != BlockType::Dead)
                return members.contains(static_cast<uint32_t>(id));
        return false;
    };
    std::set<std::pair<uint8_t, std::string>> captured;
    for (const auto *values : {&m_referenceCapturedValues, &m_valueCapturedValues, &m_capturedVariableWrites})
        for (const auto &value : *values)
            captured.emplace(value.regIndex, m_currentFunction->GetVarName(value.regIndex, value.version));
    const auto consider = [&](const SSARef &value) {
        if (ReadersPast(value, loop).empty() || ComesRound(value, loop))
            return;
        if (const auto older = VersionAhead(loop, value.regIndex)) {
            // the variable was there before the loop
            const SSARef before{value.regIndex, *older};
            const auto users = m_currentFunction->users.find(before);
            const bool needed = users != m_currentFunction->users.end() && std::ranges::any_of(users->second, [&](const LiftedInstruction *user) {
                                    return BlockDominates(static_cast<int32_t>(loop.header), DefinitionBlock(user));
                                });
            // one of its name would hide what the loop still reads
            if (needed && m_currentFunction->GetVarName(before.regIndex, before.version) == m_currentFunction->GetVarName(value.regIndex, value.version))
                return;
            // past the loop it may be read as one with what other ways there leave in the variable
            if ((needed || (blocks[loop.header].lpHead &&
                            JoinsValueFromElsewhere(value, static_cast<int32_t>(loop.header), blocks[loop.header].lpHead->instructionIndex))) &&
                VariableOf(before) == VariableOf(value))
                return;
        }
        const auto name = m_currentFunction->GetVarName(value.regIndex, value.version);
        // a parameter is there from the start
        if (IsParameterRegister(value.regIndex) && name == m_currentFunction->GetVarName(value.regIndex, 0))
            return;
        if (captured.contains({value.regIndex, name})) {
            // a pass that ends its cell made it; any other cell was there before the loop
            if (std::ranges::any_of(m_currentFunction->lpLiftedFunction->upvalueCloses, [&](const auto &close) {
                    return close.second <= value.regIndex && inPass(close.first);
                }))
                throw Fission::DecompilerError("a captured value of a loop pass is read past the loop");
            return;
        }
        if (names.insert(name).second)
            nodes.push_back(Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(name)));
        m_definedRegisters.insert(value.regIndex);
    };
    for (const uint32_t id : members) {
        if (id != loop.header)
            for (const auto &phi : blocks[id].phiNodes)
                consider({static_cast<uint8_t>(phi.operands[0].value.reg), phi.operands[0].ssaVersion});
        if (!blocks[id].lpHead)
            continue;
        for (const auto *inst = blocks[id].lpHead; inst <= blocks[id].lpTail; ++inst)
            // the variables of an inner loop are seen to with that loop
            if (const auto defs = m_defsByInstruction.find(inst);
                defs != m_defsByInstruction.end() && inst->operation != LiftedOperation::FORNLOOP && inst->operation != LiftedOperation::FORGLOOP)
                std::ranges::for_each(defs->second, consider);
    }
}

// a local the loop's code declares is declared ahead of the loop when code past it reads the value
void ASTLifter::MoveOutOfLoop(uint32_t index, std::vector<std::shared_ptr<Statement>> &nodes, size_t start) {
    const auto &blocks = m_currentFunction->basicBlocks;
    const auto &loop = m_currentFunction->loopTable.loops[index];
    const auto past = [&](int32_t at) {
        // what a flag leads to stands behind the loops it leaves
        return at >= 0 && ((loop.follow && BlockDominates(static_cast<int32_t>(*loop.follow), at)) || !BlockDominates(static_cast<int32_t>(loop.header), at) ||
                           std::ranges::any_of(m_leaves, [&](const LoopLeave &leave) {
                               return !leave.continues && BlockDominates(static_cast<int32_t>(leave.target), at);
                           }));
    };
    const auto readPast = [&](const SSARef &value) {
        std::vector<SSARef> held{value};
        for (size_t at = 0; at < held.size(); ++at) {
            const auto users = m_currentFunction->users.find(held[at]);
            if (users == m_currentFunction->users.end())
                continue;
            for (const auto *user : users->second) {
                const bool merge = user->operation == LiftedOperation::PHI;
                if (merge && !m_livePhis.contains(user))
                    continue;
                if (past(DefinitionBlock(user)))
                    return true;
                // what takes the value in place is written where its own reader is
                if (const auto defs = m_defsByInstruction.find(user); !merge && defs != m_defsByInstruction.end() && ShouldInline(user))
                    held.insert(held.end(), defs->second.begin(), defs->second.end());
            }
        }
        return false;
    };
    std::set<std::string> names;
    const auto consider = [&](const SSARef &value) {
        if (std::ranges::none_of(
                blocks[loop.header].phiNodes,
                [&](const LiftedInstruction &phi) { return phi.operands[0].value.reg == value.regIndex && m_livePhis.contains(&phi); }
            ) &&
            readPast(value))
            names.insert(m_currentFunction->GetVarName(value.regIndex, value.version));
    };
    // the ways out are written in the loop too
    std::vector<uint32_t> body{loop.header};
    boost::unordered_flat_set<uint32_t> seen{loop.header};
    for (size_t at = 0; at < body.size(); ++at) {
        const auto &block = blocks[body[at]];
        for (const uint32_t next : block.successors)
            if (next < blocks.size() && !past(static_cast<int32_t>(next)) && seen.insert(next).second)
                body.push_back(next);
        if (at != 0)
            for (const auto &phi : block.phiNodes)
                consider({static_cast<uint8_t>(phi.operands[0].value.reg), phi.operands[0].ssaVersion});
        for (const auto *inst = block.lpHead; inst && inst <= block.lpTail; ++inst)
            if (const auto defs = m_defsByInstruction.find(inst); defs != m_defsByInstruction.end() && !ShouldInline(inst))
                std::ranges::for_each(defs->second, consider);
    }
    for (const auto &name : names) {
        bool moved = false;
        for (size_t at = start; at < nodes.size(); ++at)
            if (nodes[at]->nodeKind != ASTNodeKind::VariableDeclaration) {
                std::vector one{nodes[at]};
                moved |= AssignInstead(one, name, true);
            }
        if (moved)
            nodes.insert(
                nodes.begin() + static_cast<std::ptrdiff_t>(start), Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(name))
            );
    }
}

bool ASTLifter::KeepLoopVariable(
    const Fission::LoopInfo &loop, uint8_t reg, std::shared_ptr<Expression> &variable, std::vector<std::shared_ptr<Statement>> &body,
    std::vector<std::shared_ptr<Statement>> &nodes
) {
    if (m_currentFunction->selectorsFrom == 0)
        return false;
    const auto unique = [&](std::string name) {
        const std::string base = name + "_last";
        name = base;
        for (int suffix = 2; IsNameTaken(name); ++suffix)
            name = std::format("{}_{}", base, suffix);
        return name;
    };
    const auto name = [](const std::string &text) { return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(text)); };
    std::vector<SSARef> past;
    for (const auto &[value, _] : m_currentFunction->users) {
        const auto *definition = value.regIndex == reg ? m_currentFunction->GetDefinition({LiftedOperandType::Register, {reg}, value.version}) : nullptr;
        const int32_t at = definition ? DefinitionBlock(definition) : -1;
        if (at < 0 || !BlockDominates(static_cast<int32_t>(loop.header), at) || ReadersPast(value, loop).empty() ||
            (loop.follow && BlockDominates(static_cast<int32_t>(*loop.follow), at)))
            continue;
        if (!(definition->operation == LiftedOperation::PHI && at == static_cast<int32_t>(loop.header)) && at != static_cast<int32_t>(loop.latch))
            throw Fission::DecompilerError("a loop variable written in its loop is read past it");
        past.push_back(value);
    }
    std::set<std::string> merged;
    bool read = false;
    for (const auto &value : past)
        for (const auto *user : ReadersPast(value, loop))
            if (user->operation == LiftedOperation::PHI)
                merged.insert(m_currentFunction->GetVarName(user->operands[0].value.reg, user->operands[0].ssaVersion));
            else
                read = true;
    if (past.empty())
        return false;
    const auto inside = NodeCast<IdentifierExpressionNode>(variable)->identifier->name;
    if (merged.contains(inside)) {
        // the body goes on under the name the merge has
        if (std::ranges::any_of(past, [&](const SSARef &value) { return m_referenceCapturedValues.contains(value) || m_valueCapturedValues.contains(value); }))
            throw Fission::DecompilerError("a captured value of a loop pass is read past the loop");
        variable = name(unique(inside));
    }
    for (const auto &target : merged) {
        body.insert(body.begin(), Fission::MakeShared<AssignmentStatementNode>(name(target), variable));
        if (!m_definedRegisters.contains(reg))
            nodes.push_back(Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(target)));
    }
    if (read) {
        const std::string last = unique(inside);
        body.insert(body.begin(), Fission::MakeShared<AssignmentStatementNode>(name(last), variable));
        nodes.push_back(Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(last)));
        for (const auto &value : past)
            m_currentFunction->SetVariableName(reg, value.version, last);
    }
    return true;
}

void ASTLifter::DeclareSharedCells(uint32_t loop, std::vector<std::shared_ptr<Statement>> &nodes) {
    const auto &blocks = m_currentFunction->basicBlocks;
    const auto &info = m_currentFunction->loopTable.loops[loop];
    DeclareOutliving(loop, nodes);
    if ((m_referenceCaptureStarts.empty() && m_valueCapturedValues.empty()) || !blocks[info.latch].lpTail)
        return;
    int32_t loopEnd = blocks[info.latch].lpTail->instructionIndex;
    if (info.follow && blocks[*info.follow].lpHead)
        loopEnd = PrunedJumpBack(loopEnd, blocks[*info.follow].lpHead->instructionIndex);
    const auto &closes = m_currentFunction->lpLiftedFunction->upvalueCloses;
    const auto members = NaturalLoopBlocks(blocks, info.header, info.latch);
    // a value the loop leaves behind for a closure made after it
    const auto outlives = [&](const SSARef &value) {
        const auto users = m_currentFunction->users.find(value);
        return m_valueCapturedValues.contains(value) && users != m_currentFunction->users.end() &&
               std::ranges::none_of(users->second, [&](const LiftedInstruction *user) { return members.contains(static_cast<uint32_t>(BlockOf(user))); });
    };
    for (const uint32_t id : members) {
        const auto &member = blocks[id];
        if (!member.lpHead || !member.lpTail)
            continue;
        for (const auto *inst = member.lpHead; inst <= member.lpTail; ++inst) {
            if (inst->operands.empty() || inst->operands[0].type != LiftedOperandType::Register)
                continue;
            const auto &target = inst->operands[0];
            const SSARef targetRef{static_cast<uint8_t>(target.value.reg), target.ssaVersion};
            const bool leftBehind = outlives(targetRef);
            if (!leftBehind && !m_referenceCaptureStarts.contains(targetRef))
                continue;
            // a local of the register in a closed scope is not the one this write opens
            if (m_definedRegisters.contains(target.value.reg) &&
                (!m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty() || OlderLocalEncloses(targetRef, static_cast<int32_t>(id))))
                continue;
            // the arms of a choice ahead of the loop hold the variable already
            if (const auto ahead = VersionAhead(info, targetRef.regIndex);
                !leftBehind && ahead && MadeAhead(info, {targetRef.regIndex, *ahead}) &&
                m_currentFunction->GetVarName(targetRef.regIndex, *ahead) == m_currentFunction->GetVarName(targetRef.regIndex, targetRef.version))
                continue;
            // a comparison or store reads its first operand; only a definition opens the cell here
            if (const auto defs = m_defsByInstruction.find(inst); defs == m_defsByInstruction.end() || !std::ranges::contains(defs->second, targetRef))
                continue;
            if (!leftBehind && std::ranges::any_of(closes, [&](const auto &close) {
                    return close.first > inst->instructionIndex && close.first <= loopEnd && close.second <= target.value.reg;
                }))
                continue;
            nodes.push_back(Fission::MakeShared<VariableDeclarationNode>(
                Fission::MakeShared<Identifier>(m_currentFunction->GetVarName(target.value.reg, target.ssaVersion))
            ));
            m_definedRegisters.insert(target.value.reg);
            m_hoistedRegisters.insert(target.value.reg);
            if (leftBehind)
                m_declaredAhead.insert(targetRef);
        }
    }
}

std::shared_ptr<Expression> ASTLifter::LiftLoopTests(const Fission::LoopCondition &condition, std::pair<size_t, bool> part) {
    using Term = Fission::LoopCondition::Term;
    const auto &blocks = m_currentFunction->basicBlocks;
    const auto &terms = condition.terms;
    std::function<std::shared_ptr<Expression>(std::pair<size_t, bool>)> render = [&](std::pair<size_t, bool> part) -> std::shared_ptr<Expression> {
        Fission::CheckDecompileDeadline();
        const auto [index, negate] = part;
        const auto &term = terms[index];
        const auto side = [&](size_t at) { return render({term.parts[at].first, term.parts[at].second != negate}); };
        if (term.kind == Term::Kind::Test) {
            auto test = LiftCondition(blocks[term.block].lpTail);
            return negate ? InvertCondition(test) : test;
        }
        if (term.kind == Term::Kind::Choice) {
            auto test = render(term.parts[0]);
            auto yes = side(1);
            return Fission::MakeShared<IfExpressionNode>(test, yes, side(2));
        }
        auto left = side(0);
        return Fission::MakeShared<BinaryExpressionNode>((term.kind == Term::Kind::And) != negate ? "and" : "or", left, side(1));
    };
    return render(part);
}

std::shared_ptr<Expression> ASTLifter::SettleLoopTests(
    const Fission::LoopCondition &condition, const boost::unordered_flat_map<uint32_t, std::vector<std::shared_ptr<Statement>>> &between,
    std::vector<std::shared_ptr<Statement>> &body
) {
    using Term = Fission::LoopCondition::Term;
    using Part = std::pair<size_t, bool>;
    const auto &terms = condition.terms;
    // a term comes after its parts
    std::vector<char> runsCode;
    for (const auto &term : terms)
        runsCode.push_back(
            term.kind == Term::Kind::Test ? between.contains(term.block)
                                          : std::ranges::any_of(term.parts, [&](const Part &part) { return runsCode[part.first] != 0; })
        );
    std::function<std::shared_ptr<Expression>(Part, std::vector<std::shared_ptr<Statement>> &)> settle =
        [&](Part part, std::vector<std::shared_ptr<Statement>> &into) -> std::shared_ptr<Expression> {
        Fission::CheckDecompileDeadline();
        const auto &term = terms[part.first];
        const auto side = [&](size_t at) { return Part{term.parts[at].first, term.parts[at].second != part.second}; };
        if (term.kind == Term::Kind::Test) {
            if (const auto code = between.find(term.block); code != between.end())
                into.insert(into.end(), code->second.begin(), code->second.end());
            return LiftLoopTests(condition, part);
        }
        if (!runsCode[part.first])
            return LiftLoopTests(condition, part);
        const bool choice = term.kind == Term::Kind::Choice, both = (term.kind == Term::Kind::And) != part.second;
        auto first = settle(choice ? term.parts[0] : side(0), into);
        if (!choice && !runsCode[term.parts[1].first])
            return Fission::MakeShared<BinaryExpressionNode>(both ? "and" : "or", first, LiftLoopTests(condition, side(1)));
        std::string name = std::format("__fission_done_{}", part.first);
        for (int suffix = 2; IsNameTaken(name); ++suffix)
            name = std::format("__fission_done_{}_{}", part.first, suffix);
        const auto done = [&] { return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(name)); };
        const auto arm = [&](size_t at) {
            std::vector<std::shared_ptr<Statement>> statements;
            auto value = settle(side(at), statements);
            statements.push_back(Fission::MakeShared<AssignmentStatementNode>(done(), value));
            return CreateBlock(statements);
        };
        into.push_back(Fission::MakeShared<VariableDeclarationNode>(done(), choice ? nullptr : first));
        auto branch = Fission::MakeShared<IfStatementNode>();
        branch->condition = choice ? first : both ? std::shared_ptr<Expression>(done()) : InvertCondition(done());
        branch->thenBranch = arm(1);
        if (choice)
            branch->elseBranch = arm(2);
        into.push_back(branch);
        return done();
    };

    // any of these ends the loop, so what stands ahead of code is a `break`
    std::vector<Part> ends, pending{condition.whole};
    while (!pending.empty()) {
        const Part part = pending.back();
        pending.pop_back();
        const auto &term = terms[part.first];
        if ((term.kind == Term::Kind::And || term.kind == Term::Kind::Or) && (term.kind == Term::Kind::And) == part.second)
            for (const size_t at : {1, 0})
                pending.emplace_back(term.parts[at].first, term.parts[at].second != part.second);
        else
            ends.push_back(part);
    }
    std::shared_ptr<Expression> any;
    for (const Part &part : ends) {
        if (any && runsCode[part.first]) {
            auto leave = Fission::MakeShared<IfStatementNode>();
            leave->condition = std::exchange(any, nullptr);
            leave->thenBranch = CreateBlock({Fission::MakeShared<BreakStatementNode>()});
            body.push_back(leave);
        }
        auto test = settle(part, body);
        any = any ? Fission::MakeShared<BinaryExpressionNode>("or", any, test) : test;
    }
    return any;
}

std::vector<std::string> ASTLifter::ShareUntilValues(const Fission::LoopInfo &loop, std::vector<std::pair<uint8_t, bool>> &registers) {
    std::vector<std::string> shared;
    const auto &blocks = m_currentFunction->basicBlocks;
    for (const auto &phi : blocks[loop.continueAt].phiNodes) {
        if (phi.operands.size() < 3 || phi.operands[0].type != LiftedOperandType::Register || !m_livePhis.contains(&phi) ||
            std::ranges::any_of(phi.operands, [&](const LiftedOperand &version) {
                const SSARef ref{static_cast<uint8_t>(version.value.reg), version.ssaVersion};
                return version.type == LiftedOperandType::Register && (m_valueCapturedValues.contains(ref) || m_referenceCapturedValues.contains(ref));
            }))
            continue;
        const uint8_t reg = static_cast<uint8_t>(phi.operands[0].value.reg);
        const auto users = m_currentFunction->users.find(SSARef{reg, phi.operands[0].ssaVersion});
        if (users == m_currentFunction->users.end() || users->second.empty() || m_currentFunction->IsConsumedByPhi(phi.operands[0]) ||
            !std::ranges::all_of(users->second, [&](const LiftedInstruction *user) {
                return m_deferToConditionInline.contains(user) || std::ranges::any_of(loop.tests, [&](uint32_t id) { return blocks[id].lpTail == user; });
            }))
            continue;
        const bool armsInBody = std::all_of(phi.operands.begin() + 1, phi.operands.end(), [&](const LiftedOperand &input) {
            const auto *definition = input.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(input) : nullptr;
            const int32_t at = definition ? DefinitionBlock(definition) : -1;
            return at >= 0 && at != static_cast<int32_t>(loop.continueAt) && BlockDominates(static_cast<int32_t>(loop.header), at);
        });
        if (!armsInBody)
            continue;
        const std::string name = m_currentFunction->GetVarName(reg, phi.operands[0].ssaVersion);
        for (size_t k = 1; k < phi.operands.size(); ++k)
            m_currentFunction->SetVariableName(reg, phi.operands[k].ssaVersion, name);
        shared.push_back(name);
        // only the test reads the merge, so an older local in the register is dead here
        registers.emplace_back(reg, m_definedRegisters.erase(reg) != 0);
    }
    return shared;
}

static std::vector<std::shared_ptr<Statement>> *LoopStatements(Statement &statement) {
    const auto of = [](const auto &body) { return body ? &body->body : nullptr; };
    switch (statement.nodeKind) {
    case ASTNodeKind::WhileStatement:
        return of(static_cast<WhileStatementNode &>(statement).body);
    case ASTNodeKind::RepeatStatement:
        return of(static_cast<RepeatStatementNode &>(statement).body);
    case ASTNodeKind::ForNumeric:
        return of(static_cast<ForNumericNode &>(statement).lpLoopBody);
    case ASTNodeKind::ForGeneral:
        return of(static_cast<ForGeneralNode &>(statement).body);
    default:
        return nullptr;
    }
}

// Turns the arms' declarations of `name` into assignments; whether there were any.
bool ASTLifter::AssignInstead(std::vector<std::shared_ptr<Statement>> &statements, const std::string &name, bool inLoops) {
    bool found = false;
    for (auto it = statements.begin(); it != statements.end();) {
        if (ResultNamed(*it, name)) {
            const auto at = static_cast<size_t>(it - statements.begin());
            const size_t added = AssignResults(statements, at, name);
            it = statements.begin() + static_cast<std::ptrdiff_t>(at + added + 1);
            found = true;
            continue;
        }
        const auto declaration = NodeCast<VariableDeclarationNode>(*it);
        const auto target = declaration ? NodeCast<IdentifierExpressionNode>(declaration->identifier) : nullptr;
        if (target && target->identifier && target->identifier->name == name) {
            found = true;
            if (!declaration->value) {
                it = statements.erase(it);
                continue;
            }
            *it = Fission::MakeShared<AssignmentStatementNode>(declaration->identifier, declaration->value);
        } else if (const auto branch = NodeCast<IfStatementNode>(*it)) {
            if (branch->thenBranch)
                found |= AssignInstead(branch->thenBranch->body, name, inLoops);
            if (branch->elseBranch)
                found |= AssignInstead(branch->elseBranch->body, name, inLoops);
        } else if (const auto nested = NodeCast<BlockStatementNode>(*it)) {
            found |= AssignInstead(nested->body, name, inLoops);
        } else if (
            const auto wrapped = NodeCast<ExpressionStatementNode>(*it);
            const auto function = wrapped ? NodeCast<FunctionDeclarationNode>(wrapped->expression) : NodeCast<FunctionDeclarationNode>(*it)
        ) {
            if (function->bIsLocalDeclaration && function->functionName == name) {
                function->bIsLocalDeclaration = false;
                found = true;
            }
        } else if (auto *body = inLoops ? LoopStatements(**it) : nullptr) {
            found |= AssignInstead(*body, name, inLoops);
        }
        ++it;
    }
    return found;
}

ControlFlowTask ASTLifter::LiftLoop(uint32_t index, boost::unordered_flat_set<uint32_t> &visited) {
    using Kind = Fission::LoopInfo::Kind;
    const auto &blocks = m_currentFunction->basicBlocks;
    auto loop = m_currentFunction->loopTable.loops[index];
    const auto condition = loop.tests.empty() ? std::nullopt : Fission::FoldLoopTests(blocks, loop);
    if (!loop.tests.empty() && !condition)
        throw Fission::DecompilerError(std::format("the tests of the loop at B{} are no one condition", loop.header));
    const auto keepsValue = [&](uint32_t id) {
        return std::any_of(blocks[id].lpHead, blocks[id].lpTail, [&](const LiftedInstruction &instruction) {
            const bool closure = instruction.operation == LiftedOperation::NEWCLOSURE || instruction.operation == LiftedOperation::DUPCLOSURE;
            return instruction.operation != LiftedOperation::NOP && instruction.operation != LiftedOperation::CAPTURE && !IsFastCall(instruction.operation) &&
                   !ShouldInline(&instruction) && (closure || !m_deferToConditionInline.contains(&instruction));
        });
    };
    // a later test that keeps a value in a local cannot stand in a condition; as code of the body it can
    if (loop.kind == Kind::While && std::ranges::any_of(loop.tests, [&](uint32_t id) { return id != loop.header && keepsValue(id); })) {
        loop.kind = Kind::Endless;
        loop.tests.clear();
    }
    std::vector<std::shared_ptr<Statement>> nodes, body;
    const auto append = [](std::vector<std::shared_ptr<Statement>> &to, const std::vector<std::shared_ptr<Statement>> &from) {
        to.insert(to.end(), from.begin(), from.end());
    };

    DeclareSharedCells(index, nodes);
    m_openLoops.push_back(index);
    m_loopExitStack.push_back(loop.follow.value_or(InvalidBlockId));
    visited.insert(loop.tests.begin(), loop.tests.end());
    visited.insert(loop.latch);

    const auto outerDeferred = std::exchange(m_deferToConditionInline, {});
    for (const uint32_t id : loop.kind == Kind::Repeat ? loop.tests : std::vector<uint32_t>{}) {
        std::vector<std::pair<LiftedOperand, const LiftedInstruction *>> pending;
        for (const auto &operand : blocks[id].lpTail->operands)
            pending.emplace_back(operand, blocks[id].lpTail);
        while (!pending.empty()) {
            const auto [operand, reader] = pending.back();
            pending.pop_back();
            const auto *definition = operand.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(operand) : nullptr;
            if (definition && BlockOf(definition) == static_cast<int>(id))
                DeferIntoCondition(*definition, {static_cast<uint8_t>(operand.value.reg), operand.ssaVersion}, reader, pending);
        }
    }
    // then the tests run on from the body, which no `continue` can get to
    if (loop.kind == Kind::Repeat && std::ranges::any_of(loop.tests, [&](uint32_t id) { return id != loop.continueAt && keepsValue(id); }))
        loop.joinsAtTest = m_currentFunction->loopTable.loops[index].joinsAtTest = true;
    // what the first test's block runs ahead of the test, and what others run ahead of theirs
    const auto liftTests = [&](uint32_t entry, boost::unordered_flat_map<uint32_t, std::vector<std::shared_ptr<Statement>>> &between) {
        auto ahead = LiftBlockInstructions(blocks[entry]);
        for (const uint32_t id : loop.tests)
            if (id != entry)
                for (auto &statement : LiftBlockInstructions(blocks[id]))
                    (statement->nodeKind == ASTNodeKind::Comment ? ahead : between[id]).push_back(std::move(statement));
        return ahead;
    };

    if (loop.kind == Kind::Repeat) {
        std::vector<std::pair<uint8_t, bool>> sharedRegisters;
        const auto sharedNames = ShareUntilValues(loop, sharedRegisters);
        if (loop.continueAt != loop.header) {
            m_enteredHeader = loop.header;
            body = co_await LiftControlFlow(loop.header, loop.continueAt, visited);
        }
        // the test reads locals the body ends with; past an arm that left the loop they belong to the body itself
        while (!body.empty()) {
            const auto branch = NodeCast<IfStatementNode>(body.back());
            const auto leaves = [](const std::shared_ptr<BlockStatementNode> &arm) {
                return !arm->body.empty() &&
                       (arm->body.back()->nodeKind == ASTNodeKind::BreakStatement || arm->body.back()->nodeKind == ASTNodeKind::ReturnExpression);
            };
            if (!branch || !branch->thenBranch || !branch->elseBranch)
                break;
            if (!leaves(branch->thenBranch) && leaves(branch->elseBranch)) {
                branch->condition = InvertCondition(branch->condition);
                std::swap(branch->thenBranch, branch->elseBranch);
            }
            if (!leaves(branch->thenBranch))
                break;
            append(body, std::exchange(branch->elseBranch, nullptr)->body);
        }
        boost::unordered_flat_map<uint32_t, std::vector<std::shared_ptr<Statement>>> between;
        append(body, liftTests(loop.continueAt, between));
        if (!between.empty() && !loop.joinsAtTest)
            throw Fission::DecompilerError(std::format("B{} runs code between the tests of a loop", between.begin()->first));
        auto repeatNode = Fission::MakeShared<RepeatStatementNode>();
        repeatNode->condition = between.empty() ? LiftLoopTests(*condition, condition->whole) : SettleLoopTests(*condition, between, body);
        for (const auto &[reg, wasDefined] : sharedRegisters)
            if (wasDefined)
                m_definedRegisters.insert(reg);
            else
                m_definedRegisters.erase(reg);
        for (const auto &name : sharedNames)
            if (AssignInstead(body, name))
                body.insert(body.begin(), Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(name)));
        // a local the body opens in the register of a variable the test reads would hide that variable from the test
        const auto carried = CarriedIntoTests(loop);
        const auto hiding = std::ranges::find_if(body, [&](const std::shared_ptr<Statement> &statement) {
            const auto declaration = NodeCast<VariableDeclarationNode>(statement);
            const auto target = declaration ? NodeCast<IdentifierExpressionNode>(declaration->identifier) : nullptr;
            const auto function = NodeCast<FunctionDeclarationNode>(statement);
            return std::ranges::any_of(carried, [&](const std::string &name) {
                return (target && target->identifier->name == name) || (function && function->bIsLocalDeclaration && function->functionName == name) ||
                       ResultNamed(statement, name);
            });
        });
        if (hiding != body.end()) {
            const auto rest = CreateBlock({hiding, body.end()});
            rest->bEmitAsDoBlock = true;
            body.erase(hiding, body.end());
            body.push_back(rest);
        }
        repeatNode->body = CreateBlock(body);
        repeatNode->bCompiled = true;
        nodes.push_back(repeatNode);
    } else {
        auto whileNode = Fission::MakeShared<WhileStatementNode>();
        whileNode->condition = Fission::MakeShared<BooleanLiteralNode>(true);
        if (loop.kind == Kind::While) {
            boost::unordered_flat_map<uint32_t, std::vector<std::shared_ptr<Statement>>> between;
            body = liftTests(loop.header, between);
            if (!between.empty())
                throw Fission::DecompilerError(std::format("B{} runs code between the tests of a loop", between.begin()->first));
            auto goesOn = LiftLoopTests(*condition, condition->whole);
            // what the header runs ahead of its test has to run on every pass
            if (body.empty()) {
                whileNode->condition = goesOn;
            } else {
                auto leave = Fission::MakeShared<IfStatementNode>();
                leave->condition = InvertCondition(goesOn);
                leave->thenBranch = CreateBlock({Fission::MakeShared<BreakStatementNode>()});
                body.push_back(leave);
            }
            append(body, co_await LiftControlFlow(condition->body, loop.latch, visited));
        } else if (loop.latch != loop.header) {
            if (loop.follow)
                // a value first written by the loop's break arms is read after it: declare it ahead of the loop
                for (const auto &phi : blocks[*loop.follow].phiNodes) {
                    if (phi.operands.size() < 2 || phi.operands[0].type != LiftedOperandType::Register)
                        continue;
                    const SSARef merged{static_cast<uint8_t>(phi.operands[0].value.reg), phi.operands[0].ssaVersion};
                    const bool held = m_definedRegisters.contains(merged.regIndex);
                    const auto writtenHere = std::count_if(phi.operands.begin() + 1, phi.operands.end(), [&](const LiftedOperand &input) {
                        const auto *definition = input.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(input) : nullptr;
                        return definition && BlockDominates(static_cast<int32_t>(loop.header), BlockOf(definition));
                    });
                    // the arm of an `if` around the loop can join there too
                    if (writtenHere != static_cast<std::ptrdiff_t>(phi.operands.size()) - 1 && (writtenHere == 0 || !m_livePhis.contains(&phi)))
                        continue;
                    if (held && (!m_livePhis.contains(&phi) || !MergeOpensRecordedLocal(merged, loop.header)))
                        continue;
                    // the arms of a choice ahead of the loop hold the variable already
                    if (!held && std::any_of(phi.operands.begin() + 1, phi.operands.end(), [&](const LiftedOperand &input) {
                            return input.type == LiftedOperandType::Register && MadeAhead(loop, {merged.regIndex, input.ssaVersion}) &&
                                   m_currentFunction->GetVarName(merged.regIndex, input.ssaVersion) ==
                                       m_currentFunction->GetVarName(merged.regIndex, merged.version);
                        }))
                        continue;
                    nodes.push_back(Fission::MakeShared<VariableDeclarationNode>(
                        Fission::MakeShared<Identifier>(m_currentFunction->GetVarName(phi.operands[0].value.reg, phi.operands[0].ssaVersion))
                    ));
                    m_definedRegisters.insert(merged.regIndex);
                    if (!held)
                        m_hoistedRegisters.insert(merged.regIndex);
                }
            m_enteredHeader = loop.header;
            body = co_await LiftControlFlow(loop.header, loop.latch, visited);
        }
        append(body, LiftBlockInstructions(blocks[loop.latch]));
        whileNode->body = CreateBlock(body);
        nodes.push_back(whileNode);
    }

    m_deferToConditionInline = outerDeferred;
    m_loopExitStack.pop_back();
    m_openLoops.pop_back();
    co_return nodes;
}

ControlFlowTask ASTLifter::LiftControlFlow(uint32_t currentBlockId, uint32_t stopBlockId, boost::unordered_flat_set<uint32_t> &visited) {
    std::vector<std::shared_ptr<Statement>> nodes;
    const auto markEarlyForExitIn = [&](std::vector<std::shared_ptr<Statement>> &into, uint32_t target) {
        for (auto it = m_earlyForExits.rbegin(); it != m_earlyForExits.rend(); ++it)
            if (it->first == target && !it->second.empty()) {
                auto name = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(it->second));
                into.push_back(Fission::MakeShared<AssignmentStatementNode>(name, Fission::MakeShared<BooleanLiteralNode>(true)));
                break;
            }
    };
    const auto markEarlyForExit = [&](uint32_t target) { markEarlyForExitIn(nodes, target); };
    // ends each way out through several loops at the loop just closed, whose nodes begin at `start`
    const auto closeLoop = [&](size_t start, uint32_t opened) {
        const size_t level = m_openLoops.size();
        if (const auto outliving = m_outliving.find(opened); outliving != m_outliving.end())
            for (const auto &name : outliving->second)
                for (size_t at = start; at < nodes.size(); ++at)
                    if (nodes[at]->nodeKind != ASTNodeKind::VariableDeclaration) {
                        std::vector one{nodes[at]};
                        AssignInstead(one, name, true);
                    }
        MoveOutOfLoop(opened, nodes, start);
        std::erase_if(m_leaves, [&](const LoopLeave &leave) {
            const auto flag = [&] { return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(leave.flag)); };
            const bool here = leave.level + 1 == level;
            std::vector<std::shared_ptr<Statement>> way;
            if (here && leave.continues) {
                if (leave.target != m_currentFunction->loopTable.loops[m_openLoops.back()].header)
                    way.push_back(LatchCopy(leave.target));
                way.push_back(Fission::MakeShared<ContinueStatementNode>());
            } else {
                if (here)
                    markEarlyForExitIn(way, leave.target);
                way.push_back(Fission::MakeShared<BreakStatementNode>());
            }
            auto guard = Fission::MakeShared<IfStatementNode>();
            guard->condition = flag();
            guard->thenBranch = CreateBlock(way);
            nodes.push_back(guard);
            if (here)
                nodes.insert(
                    nodes.begin() + static_cast<std::ptrdiff_t>(start),
                    Fission::MakeShared<VariableDeclarationNode>(flag(), Fission::MakeShared<BooleanLiteralNode>(false))
                );
            return here;
        });
    };

    const auto breaksToNaturalExit = [&](uint32_t id) {
        if (m_loopExitStack.empty())
            return false;
        for (auto it = m_earlyForExits.rbegin(); it != m_earlyForExits.rend(); ++it)
            if (it->second.empty() && it->first == id && std::next(it) != m_earlyForExits.rend() && std::next(it)->first == m_loopExitStack.back())
                return true;
        return false;
    };

    // true only for the first block of this call (the branch/region entry). A visited block met here is
    // a shared branch arm; met later in the linear walk it is a genuine convergence that must stop.
    bool atEntryBlock = true;
    // the walk starts a pass of the innermost open loop
    bool entering = std::exchange(m_enteredHeader, InvalidBlockId) == currentBlockId;
    const bool passBody = entering;
    // blocks this walk has lifted; a visited block outside it was lifted by another arm
    boost::unordered_flat_set<uint32_t> walked;
    const auto blockHasEffect = [&](uint32_t id) {
        const size_t definitions = m_currentFunction->definitionMap.size();
        if (const auto cached = m_cfBlockEffects.find(id);
            cached != m_cfBlockEffects.end() && cached->second.definitions == definitions && cached->second.epoch == m_cfGraphEpoch)
            return cached->second.effect;
        const auto &candidate = m_currentFunction->basicBlocks[id];
        bool effect = false;
        for (const LiftedInstruction *instruction = candidate.lpHead; instruction && instruction <= candidate.lpTail; ++instruction)
            // the block's own test renders as the condition, and a store into a fresh table as its member
            if ((instruction != candidate.lpTail || candidate.successors.size() < 2) &&
                (StaysAsStatement(instruction) ||
                 (CanOperationRaise(instruction->operation) && instruction->operation != LiftedOperation::SETTABLE &&
                  instruction->operation != LiftedOperation::SETTABLEKS && instruction->operation != LiftedOperation::SETTABLEN))) {
                effect = true;
                break;
            }
        m_cfBlockEffects.insert_or_assign(id, CfBlockEffect{definitions, m_cfGraphEpoch, effect});
        return effect;
    };
    const auto isReturnOnly = [&](uint32_t id) {
        const auto &candidate = m_currentFunction->basicBlocks[id];
        return candidate.bType == BlockType::Return && std::all_of(candidate.lpHead, candidate.lpTail + 1, [](const LiftedInstruction &instruction) {
                   return instruction.operation == LiftedOperation::RETURN || instruction.operation == LiftedOperation::NOP;
               });
    };
    // the innermost loop's latch is the one exiting to the innermost loop exit
    const auto isInnermostLatch = [&](uint32_t id) { return IsInnermostLoopLatch(id); };

    std::shared_ptr<BlockLift> previousLift;

    // iterative tail-traversal: recursing the linear `after` continuation overflows the stack on long
    // `if .. return end; ...` chains. branch/loop bodies still recurse (bounded by nesting depth).
    uint64_t walkBudgetCounter = 0;
    while (true) {
        if ((++walkBudgetCounter & 0x3FF) == 0)
            Fission::CheckDecompileDeadline();
        if (currentBlockId == InvalidBlockId || currentBlockId >= m_currentFunction->basicBlocks.size())
            break;
        // a block that is but a jump back out of the open loop is where it goes
        if (const auto &jump = m_currentFunction->basicBlocks[currentBlockId];
            !entering && currentBlockId != stopBlockId && !m_openLoops.empty() && currentBlockId != m_loopExitStack.back() &&
            !breaksToNaturalExit(currentBlockId) && jump.lpHead && jump.lpHead == jump.lpTail && jump.lpTail->operation == LiftedOperation::JUMP &&
            jump.successors.size() == 1 && jump.successors.front() < currentBlockId &&
            m_currentFunction->loopTable.RoleOf(m_openLoops.back(), currentBlockId) != Fission::EdgeRole::Continue &&
            !m_currentFunction->loopTable.Contains(m_openLoops.back(), jump.successors.front()))
            currentBlockId = jump.successors.front();
        const size_t iterationStart = nodes.size();
        const auto recordTrailer = [&] {
            if (previousLift)
                previousLift->trailer.insert(previousLift->trailer.end(), nodes.begin() + static_cast<std::ptrdiff_t>(iterationStart), nodes.end());
        };
        const auto appendLiftedWalk = [&] {
            const size_t before = m_clonedNodes;
            auto copy = CloneLiftedWalk(currentBlockId, stopBlockId);
            if (!copy)
                return false;
            m_copiedAt[currentBlockId] += m_clonedNodes - before;
            nodes.insert(nodes.end(), copy->first.begin(), copy->first.end());
            if (copy->second) {
                markEarlyForExit(m_loopExitStack.back());
                nodes.push_back(Fission::MakeShared<BreakStatementNode>());
            }
            recordTrailer();
            return true;
        };

        if (m_loopExitStack.empty() && currentBlockId != stopBlockId && !visited.contains(currentBlockId)) {
            const auto &entry = m_currentFunction->basicBlocks[currentBlockId];
            if (entry.bType == BlockType::IfHeader && entry.ifStatementTrue && entry.ifStatementFalse) {
                const int32_t exitId = FindMergeBlock(*entry.ifStatementTrue, *entry.ifStatementFalse);
                if (exitId > static_cast<int32_t>(currentBlockId) && exitId < static_cast<int32_t>(m_currentFunction->basicBlocks.size()) &&
                    (stopBlockId == InvalidBlockId || exitId <= static_cast<int32_t>(stopBlockId))) {
                    const auto &exit = m_currentFunction->basicBlocks[exitId];
                    const bool plainExit = exit.bType == BlockType::Standard || exit.bType == BlockType::Return;
                    if ((plainExit || exit.bType == BlockType::IfHeader || exit.bType == BlockType::LoopHeader) && exit.predecessors.size() > 1 &&
                        exit.phiNodes.empty()) {
                        // The retry below hunts endless-loop bodies and loop-jump joins; every use of
                        // its result (the latch-pred alternative, bodyNeverFallsOut) requires a
                        // LoopLatch, so a loop-free function skips the two full-graph walks outright
                        // with identical behavior (the wrapper conditions cannot fire without one).
                        int32_t bodyId = InvalidBlockId;
                        if (m_hasLoopLatch) {
                            m_loopExitStack.push_back(static_cast<uint32_t>(exitId));
                            bodyId = FindMergeBlock(*entry.ifStatementTrue, *entry.ifStatementFalse, true);
                            m_loopExitStack.pop_back();
                        }
                        // a loop whose body ends in an endless loop loses its back edge; the test skipping the body is its only normal exit
                        const auto bodyNeverFallsOut = [&] {
                            if (std::ranges::find(exit.predecessors, currentBlockId) == exit.predecessors.end())
                                return false;
                            // tests jumping to the exit are its breaks; falling into it or returning is an ordinary arm
                            boost::unordered_flat_set<uint32_t> seen;
                            bool endless = false;
                            for (std::vector<uint32_t> pending{static_cast<uint32_t>(bodyId)}; !pending.empty();) {
                                const uint32_t id = pending.back();
                                pending.pop_back();
                                if (id >= m_currentFunction->basicBlocks.size())
                                    return false;
                                const auto &block = m_currentFunction->basicBlocks[id];
                                if (!seen.insert(id).second)
                                    continue;
                                if (block.bType == BlockType::Return || block.successors.empty())
                                    return false;
                                endless |= block.bType == BlockType::LoopLatch && block.bTerminator == BlockTerminator::Unconditional;
                                for (const uint32_t successor : block.successors) {
                                    if (successor == static_cast<uint32_t>(exitId)) {
                                        if (block.bTerminator != BlockTerminator::Conditional || block.bType == BlockType::LoopHeader ||
                                            block.bType == BlockType::LoopLatch)
                                            return false;
                                        continue;
                                    }
                                    pending.push_back(successor);
                                }
                            }
                            return endless;
                        };
                        if (bodyId > static_cast<int32_t>(currentBlockId) && bodyId < exitId &&
                            std::ranges::any_of(
                                exit.predecessors,
                                [&](uint32_t pred) {
                                    return pred < static_cast<uint32_t>(bodyId) &&
                                           m_currentFunction->basicBlocks[pred].ifStatementTrue == static_cast<uint32_t>(exitId);
                                }
                            ) &&
                            bodyNeverFallsOut()) {
                            m_loopExitStack.push_back(static_cast<uint32_t>(exitId));
                            auto body = co_await LiftControlFlow(currentBlockId, static_cast<uint32_t>(exitId), visited);
                            m_loopExitStack.pop_back();
                            // a walk lifted inside this wrapper breaks out of it, so a copy taken outside it must re-lift instead
                            for (uint32_t id = currentBlockId; id < static_cast<uint32_t>(exitId); ++id)
                                m_blockLifts.erase(id);
                            if (!body.empty() && body.back()->nodeKind == ASTNodeKind::BreakStatement)
                                body.pop_back();
                            // a nested arm's break leaves the wrapper too, so nothing before it may move out
                            const auto breaks = [](this const auto &self, const std::shared_ptr<Statement> &stmt) -> bool {
                                if (!stmt)
                                    return false;
                                if (stmt->nodeKind == ASTNodeKind::BreakStatement)
                                    return true;
                                const auto anyIn = [&](const std::shared_ptr<BlockStatementNode> &block) {
                                    return block && std::ranges::any_of(block->body, [&](const auto &inner) { return self(inner); });
                                };
                                if (const auto branch = NodeCast<IfStatementNode>(stmt))
                                    return anyIn(branch->thenBranch) || anyIn(branch->elseBranch);
                                if (const auto block = NodeCast<BlockStatementNode>(stmt))
                                    return anyIn(block);
                                return false;
                            };
                            const auto guard = std::ranges::find_if(body, breaks);
                            if (guard != body.end()) {
                                nodes.insert(nodes.end(), body.begin(), guard);
                                body.erase(body.begin(), guard);
                            }
                            auto repeat = Fission::MakeShared<RepeatStatementNode>();
                            repeat->body = CreateBlock(body);
                            repeat->condition = Fission::MakeShared<BooleanLiteralNode>(true);
                            nodes.push_back(repeat);
                            previousLift = nullptr;
                            currentBlockId = static_cast<uint32_t>(exitId);
                            continue;
                        }
                    }
                }
            }
        }

        // don't mark visited; exit is still lifted once after the loop.
        if (!entering && !m_loopExitStack.empty() && (currentBlockId == m_loopExitStack.back() || breaksToNaturalExit(currentBlockId))) {
            markEarlyForExit(currentBlockId);
            nodes.push_back(Fission::MakeShared<BreakStatementNode>());
            recordTrailer();
            break;
        }
        if (!entering && !m_openLoops.empty()) {
            const auto &open = m_currentFunction->loopTable.loops[m_openLoops.back()];
            if (currentBlockId == open.header && currentBlockId != open.continueAt && !open.IsCounted()) {
                if (open.kind == Fission::LoopInfo::Kind::Repeat)
                    throw Fission::DecompilerError(std::format("a pass of the loop at B{} ends without its test", currentBlockId));
                if (currentBlockId != stopBlockId)
                    nodes.push_back(Fission::MakeShared<ContinueStatementNode>());
                recordTrailer();
                break;
            }
        }
        // reaching the latch before this region ends skips the rest of the iteration
        if (!entering && currentBlockId != stopBlockId && !m_openLoops.empty() &&
            m_currentFunction->loopTable.RoleOf(m_openLoops.back(), currentBlockId) == Fission::EdgeRole::Continue) {
            // `continue` skips what the source places before the loop test, so the latch's own statements run here too
            nodes.push_back(LatchCopy(currentBlockId));
            // a FORNLOOP whose back edge falls through ends the loop, so reaching it leaves
            const auto *latchTail = m_currentFunction->basicBlocks[currentBlockId].lpTail;
            if (latchTail && latchTail->operation == LiftedOperation::FORNLOOP && latchTail->operands.size() > 1 && latchTail->operands[1].value.imm.n == 0)
                nodes.push_back(Fission::MakeShared<BreakStatementNode>());
            else
                nodes.push_back(Fission::MakeShared<ContinueStatementNode>());
            recordTrailer();
            break;
        }
        if (!entering && currentBlockId != stopBlockId && LeaveSeveralLoops(currentBlockId, nodes)) {
            recordTrailer();
            break;
        }

        // Duplicate only return-only merges; every other merge may carry an effect. Arms jumping to a shared exit leave it
        // to render once after them.
        if (!entering && currentBlockId == stopBlockId &&
            (currentBlockId == m_joinReturnStop || !isReturnOnly(currentBlockId) || !m_currentFunction->basicBlocks[currentBlockId].phiNodes.empty() ||
             std::ranges::any_of(m_currentFunction->basicBlocks[currentBlockId].predecessors, [&](uint32_t pred) {
                 const auto *tail = m_currentFunction->basicBlocks[pred].lpTail;
                 return tail && tail->operation == LiftedOperation::JUMP;
             })))
            break;
        // return blocks are allowed to be duplicated, as they have no successors.
        // compilers may inline the return for a break, which is annoying as fuck, and will break our lifting.
        // fuck you luauc.
        if (this->m_currentFunction->basicBlocks.at(currentBlockId).bType != BlockType::Return) {
            // a copy is this path's own: what no lift had rendered before it stays open for the walk that reaches the region later
            const auto reopenRegion = [&](const std::vector<uint32_t> &region, boost::unordered_flat_set<uint32_t> &regionVisited) {
                std::vector<int32_t> unrendered;
                for (const uint32_t id : region) {
                    regionVisited.erase(id);
                    m_renderedBlocks.erase(id);
                    const auto &regionBlock = m_currentFunction->basicBlocks[id];
                    for (const LiftedInstruction *instruction = regionBlock.lpHead; instruction && instruction <= regionBlock.lpTail; ++instruction) {
                        if (!m_emission.Emitted(instruction->instructionIndex))
                            unrendered.push_back(instruction->instructionIndex);
                        m_emission.Reopen(instruction->instructionIndex);
                    }
                }
                return unrendered;
            };
            // the block's statements once more, for this path
            const auto repeatBlock = [&](const uint32_t id) {
                boost::unordered_flat_set<uint32_t> repeated;
                const auto unrendered = reopenRegion({id}, repeated);
                const auto statements = LiftBlockInstructions(m_currentFunction->basicBlocks[id]);
                for (const int32_t index : unrendered)
                    m_emission.Reopen(index);
                nodes.insert(nodes.end(), statements.begin(), statements.end());
            };
            if (!entering && visited.contains(currentBlockId)) {
                // another arm already closed this loop; entering its header runs another iteration of the loop it heads
                if (const auto lift = m_blockLifts.find(currentBlockId); lift != m_blockLifts.end() && lift->second->loopWrapper && appendLiftedWalk())
                    break;

                // every path into a shared break block runs its statements and leaves
                if (m_currentFunction->basicBlocks[currentBlockId].bType == BlockType::Break && !m_loopExitStack.empty() &&
                    m_currentFunction->basicBlocks[currentBlockId].successors.front() == m_loopExitStack.back()) {
                    if (appendLiftedWalk())
                        break;
                    // A visited shared break tail was not cached: lift a fresh copy for this path so
                    // its statements and early-exit marker still run before the break.
                    repeatBlock(currentBlockId);
                    markEarlyForExit(m_loopExitStack.back());
                    nodes.push_back(Fission::MakeShared<BreakStatementNode>());
                    break;
                }
                // and so does every path into a shared jump back to the open loop's header
                if (const auto &shared = m_currentFunction->basicBlocks[currentBlockId];
                    shared.bType == BlockType::Continue && !m_openLoops.empty() && shared.successors.size() == 1 &&
                    shared.successors.front() == m_currentFunction->loopTable.loops[m_openLoops.back()].header) {
                    repeatBlock(currentBlockId);
                    nodes.push_back(Fission::MakeShared<ContinueStatementNode>());
                    break;
                }
                if (const auto repeated = m_repeatedTails.find(currentBlockId); repeated != m_repeatedTails.end()) {

                    if (appendLiftedWalk())
                        break;
                    if (const auto region = SharedTailRegion(
                            currentBlockId, repeated->second, m_currentFunction->lpLiftedFunction->instructions.size(), m_currentFunction->basicBlocks.size()
                        )) {
                        auto regionVisited = visited;
                        const auto unrendered = reopenRegion(*region, regionVisited);
                        auto regionNodes = co_await LiftControlFlow(currentBlockId, stopBlockId, regionVisited);
                        for (const int32_t index : unrendered)
                            m_emission.Reopen(index);
                        nodes.insert(nodes.end(), regionNodes.begin(), regionNodes.end());
                        recordTrailer();
                        break;
                    }
                }
                // Re-lift a visited pure value region when exclusive branches share it.
                const bool duplicationBudgetLeft = m_clonedNodes < m_cloneNodeBudget;
                const bool canDup = atEntryBlock && duplicationBudgetLeft;
                // A nested arm can reach a shared pure value block mid-walk: the arm's entry was a
                // jump bridge and the block was lifted by the sibling arm (the shared `or` value
                // tail). Re-lifting a single pure load into this arm is a semantic no-op and gives
                // that path the value it needs (`if c then x = n else x = 0 end`).
                const bool canDupValueArm = (atEntryBlock || !m_liftingBlocks.empty()) && duplicationBudgetLeft;
                // what is lifted again costs as much as what is cloned
                const auto charge = [&](const std::vector<uint32_t> &region) {
                    size_t cost = 0;
                    for (const uint32_t id : region)
                        cost += m_currentFunction->basicBlocks[id].lpTail - m_currentFunction->basicBlocks[id].lpHead + 1;
                    m_clonedNodes += cost;
                    m_copiedAt[currentBlockId] += cost;
                };
                // a sibling arm lifted this forward-entered block: it is a tail shared by exclusive paths, not a convergence
                const auto &visitedBlock = m_currentFunction->basicBlocks[currentBlockId];
                // a long tail is copied only when it rejoins this region's stop, never when it runs on to a return or out of a loop;
                // other paths entering it midway lift their own copies, so each path still runs it once
                const auto closedTailRegion = [&]() -> std::optional<std::vector<uint32_t>> {
                    auto region = SharedTailRegion(currentBlockId, stopBlockId, 4096, 256, false);
                    if (region && std::ranges::all_of(*region, [&](uint32_t id) {
                            const auto &block = m_currentFunction->basicBlocks[id];
                            return block.bType != BlockType::Return && std::ranges::all_of(block.successors, [&](uint32_t successor) {
                                       // the latch, loop header and exit lift as loop boundaries, leaving the copy like the stop does
                                       return successor == stopBlockId || std::ranges::find(*region, successor) != region->end() ||
                                              isInnermostLatch(successor) || (!m_loopExitStack.empty() && successor == m_loopExitStack.back()) ||
                                              (successor < m_currentFunction->basicBlocks.size() &&
                                               m_currentFunction->basicBlocks[successor].bType == BlockType::LoopHeader);
                                   });
                        }))
                        return region;
                    return std::nullopt;
                };
                // a longer tail with no loop of its own, copied rather than dropped from this path
                const auto loopFreeTailRegion = [&]() -> std::optional<std::vector<uint32_t>> {
                    auto region = SharedTailRegion(currentBlockId, stopBlockId, 1024, 64);
                    if (region && std::ranges::none_of(*region, [&](uint32_t id) {
                            const auto &block = m_currentFunction->basicBlocks[id];
                            return block.bType == BlockType::LoopHeader ||
                                   std::ranges::any_of(block.successors, [&](uint32_t successor) { return successor <= id; });
                        }))
                        return region;
                    return std::nullopt;
                };
                const bool siblingTail = !atEntryBlock && !walked.contains(currentBlockId) && duplicationBudgetLeft &&
                                         std::ranges::all_of(
                                             visitedBlock.predecessors,
                                             [&](uint32_t p) {
                                                 // a loop's own back edge (from its latch or a `continue` bridge) does not enter the tail
                                                 return !BlockDominates(static_cast<int32_t>(currentBlockId), static_cast<int32_t>(p)) || visitedBlock.bType == BlockType::LoopHeader;
                                             }
                                         );
                if (canDupValueArm && IsDuplicableValueArm(currentBlockId, stopBlockId)) {
                    // single pure value block whose successor IS the merge: fall through and re-lift inline.
                    charge({currentBlockId});
                } else if ((canDup || (siblingTail && visitedBlock.bType == BlockType::IfHeader)) && IsDuplicablePureRegion(currentBlockId, stopBlockId)) {
                    // deeper shape (`a and (b or c) and d or e`): the shared value block is followed by
                    // further truthiness tests before the merge, so its successor is not the merge and the
                    // single-block check above rejects it. re-lift the whole pure reconverging sub-region
                    // into this branch with a FRESH visited set, so the inner tests are not short-circuited
                    // away. every block in the region is a load/move or truthiness branch, so re-lifting
                    // duplicates no store, call, or raising op; semantically a no-op. bounded by the
                    // region-size cap in IsDuplicablePureRegion plus the clone budget.
                    m_clonedNodes += kMaxPureRegionBlocks;
                    m_copiedAt[currentBlockId] += kMaxPureRegionBlocks;
                    boost::unordered_flat_set<uint32_t> regionVisited;
                    auto regionNodes = co_await LiftControlFlow(currentBlockId, stopBlockId, regionVisited);
                    nodes.insert(nodes.end(), regionNodes.begin(), regionNodes.end());
                    recordTrailer();
                    break;
                } else if (
                    // a sibling arm owns the only other copy, so skipping it here drops the tail from this path
                    auto region =
                        canDup || siblingTail ? SharedTailRegion(currentBlockId, stopBlockId)
                                                    .or_else([&] { return closedTailRegion(); })
                                                    .or_else([&] { return loopFreeTailRegion(); })
                                              : std::nullopt;
                    // a pure tail reached through pure tests folds back into one short-circuit value; one that returns, breaks or continues never rejoins
                    region && (canDup || std::ranges::any_of(*region, blockHasEffect) || std::ranges::any_of(walked, blockHasEffect) ||
                               std::ranges::any_of(*region, [&](uint32_t id) {
                                   return m_currentFunction->basicBlocks[id].bType == BlockType::Return ||
                                          std::ranges::any_of(m_currentFunction->basicBlocks[id].successors, [&](uint32_t successor) {
                                       return successor != stopBlockId &&
                                              ((!m_loopExitStack.empty() && successor == m_loopExitStack.back()) || IsInnermostLoopLatch(successor));
                                   });
                               }))
                ) {
                    // a small effectful tail shared by two exclusive branch edges: each path runs it once,
                    // so emitting it in both branches keeps every effect single. clear its processed marks
                    // (as for shared return blocks) so the second copy is complete.
                    if (appendLiftedWalk())
                        break;
                    charge(*region);
                    // blocks outside the region stay visited so flow leaving it (a loop's exit) is not lifted again
                    auto regionVisited = visited;
                    const auto unrendered = reopenRegion(*region, regionVisited);
                    auto regionNodes = co_await LiftControlFlow(currentBlockId, stopBlockId, regionVisited);
                    for (const int32_t index : unrendered)
                        m_emission.Reopen(index);
                    nodes.insert(nodes.end(), regionNodes.begin(), regionNodes.end());
                    recordTrailer();
                    break;
                } else if (auto region = [&]() -> std::optional<std::vector<uint32_t>> {
                               // a tail running into a second latch of the loop ends there, as at the latch itself
                               if (!(canDup || siblingTail))
                                   return std::nullopt;
                               return SharedTailRegion(currentBlockId, stopBlockId).or_else([&] { return closedTailRegion(); }).or_else([&] {
                                   return SharedTailRegion(currentBlockId, stopBlockId, SIZE_MAX, SIZE_MAX, false);
                               });
                           }()) {
                    if (appendLiftedWalk())
                        break;
                    charge(*region);
                    auto regionVisited = visited;
                    const auto unrendered = reopenRegion(*region, regionVisited);
                    auto regionNodes = co_await LiftControlFlow(currentBlockId, stopBlockId, regionVisited);
                    for (const int32_t index : unrendered)
                        m_emission.Reopen(index);
                    nodes.insert(nodes.end(), regionNodes.begin(), regionNodes.end());
                    recordTrailer();
                    break;
                } else {
                    // the copies made so far are to blame when there have been too many
                    std::vector<uint32_t> shared;
                    if (!duplicationBudgetLeft) {
                        std::vector<std::pair<size_t, uint32_t>> costs;
                        for (const auto &[id, cost] : m_copiedAt)
                            costs.emplace_back(cost, id);
                        std::ranges::sort(costs, std::greater{});
                        for (const auto &[cost, id] : costs)
                            shared.push_back(id);
                    }
                    shared.push_back(currentBlockId);
                    throw SharedBlockError(
                        std::move(shared), std::format(
                                               "B{} is shared by more paths than copies of it are allowed for{}", currentBlockId,
                                               duplicationBudgetLeft ? "" : ": the copies already outweigh the function"
                                           )
                    );
                }
            }
        }

        if (const auto &entered = m_currentFunction->basicBlocks[currentBlockId];
            entered.bType == BlockType::Return && entered.predecessors.size() > 1 && currentBlockId != stopBlockId && appendLiftedWalk())
            break;
        if (!visited.contains(currentBlockId))
            visited.insert(currentBlockId); // prevent double insertion product of block above.
        walked.insert(currentBlockId);
        struct LiftingScope {
            std::vector<uint32_t> &stack;
            std::vector<uint32_t> &count;
            ~LiftingScope() {
                --count[stack.back()];
                stack.pop_back();
            }
        };
        if (m_liftingCount.size() <= currentBlockId)
            m_liftingCount.resize(currentBlockId + 1);
        ++m_liftingCount[currentBlockId];
        m_liftingBlocks.push_back(currentBlockId);
        const LiftingScope liftingScope{m_liftingBlocks, m_liftingCount};

        auto &block = m_currentFunction->basicBlocks[currentBlockId];
        const OriginStamp stamp{nodes, nodes.size(), block.lpTail ? block.lpTail->instructionIndex : -1};

        if (block.bType == BlockType::Return && block.predecessors.size() > 1 && currentBlockId != stopBlockId) {
            // each path into a `return` runs its own copy
            const bool copied = m_renderedBlocks.erase(currentBlockId) != 0;
            for (auto *instruction = block.lpHead; instruction && instruction <= block.lpTail; ++instruction)
                if (copied || instruction->operation == LiftedOperation::CALL || instruction->operation == LiftedOperation::CALLFB ||
                    instruction->operation == LiftedOperation::NAMECALL || instruction->operation == LiftedOperation::NAMECALLUDATA)
                    m_emission.Reopen(instruction->instructionIndex);
        }

        const uint32_t opens = LoopToOpen(currentBlockId);
        const bool counted = opens != Fission::LoopTable::kNone && m_currentFunction->loopTable.loops[opens].IsCounted();
        const auto valueChain = opens == Fission::LoopTable::kNone && block.bType != BlockType::Return ? DetectValueChain(currentBlockId) : std::nullopt;
        if (valueChain)
            for (const auto *write : valueChain->headerValues)
                m_emission.MarkEmitted(write->instructionIndex);
        // LiftLoop lifts the header itself
        auto stmts = opens != Fission::LoopTable::kNone && !counted ? std::vector<std::shared_ptr<Statement>>{} : LiftBlockInstructions(block);

        // Linear continuation for the next iteration; -1 terminates the loop.
        uint32_t nextBlockId = InvalidBlockId;
        // set where this iteration lifts the loop the block heads: the walk inside that loop cached the header as a plain
        // block, and a later entry into the header must copy the loop instead
        bool headsLiftedLoop = false;
        struct LiftRecord {
            std::unordered_map<uint32_t, std::shared_ptr<BlockLift>> &lifts;
            std::shared_ptr<BlockLift> &previous;
            const std::vector<std::shared_ptr<Statement>> &nodes;
            const uint32_t &next;
            const bool &loop;
            size_t from;
            uint32_t block;
            uint32_t exit, openLoop, stop;
            ~LiftRecord() {
                auto lift = Fission::MakeShared<BlockLift>(
                    block, next, std::vector<std::shared_ptr<Statement>>(nodes.begin() + static_cast<std::ptrdiff_t>(std::min(from, nodes.size())), nodes.end())
                );
                lift->loopWrapper = loop;
                lift->exit = exit;
                lift->loop = openLoop;
                lift->stop = stop;
                if (previous)
                    previous->successor = lift;
                previous = lift;
                // the outermost loop a header opens is lifted last
                if (const auto [cached, fresh] = lifts.try_emplace(block, lift); !fresh && loop)
                    cached->second = std::move(lift);
            }
        };
        const LiftRecord liftRecord{
            m_blockLifts,
            previousLift,
            nodes,
            nextBlockId,
            headsLiftedLoop,
            iterationStart,
            currentBlockId,
            m_loopExitStack.empty() ? InvalidBlockId : m_loopExitStack.back(),
            m_openLoops.empty() ? Fission::LoopTable::kNone : m_openLoops.back(),
            stopBlockId
        };

        const bool branches = block.bTerminator == BlockTerminator::Conditional && block.ifStatementTrue && block.ifStatementFalse;
        // a jump becomes a `break` or `continue` where it lands
        switch (opens != Fission::LoopTable::kNone                                      ? BlockType::LoopHeader
                : block.bType == BlockType::Return || block.bType == BlockType::IfHeader ? block.bType
                : branches                                                              ? BlockType::IfHeader
                                                                                        : BlockType::Standard) {
        case BlockType::IfHeader: {
            nodes.insert(nodes.end(), stmts.begin(), stmts.end()); // Body before conditional statement.

            // `x = a ~= b` materialised as a LOADB diamond is not an `if`; collapse to one assign.
            if (auto mat = DetectBooleanMaterialization(currentBlockId)) {
                nodes.push_back(mat->assignment);
                nextBlockId = mat->continueBlock;
                break;
            }
            if (valueChain) {
                for (const auto *write : valueChain->headerValues)
                    m_emission.Reopen(write->instructionIndex);
                for (const uint32_t id : valueChain->blocks) {
                    visited.insert(id);
                    walked.insert(id);
                }
                const auto definedBefore = m_definedRegisters;
                const auto arm = Fission::MakeShared<IfStatementNode>();
                arm->thenBranch = Fission::MakeShared<BlockStatementNode>();
                arm->thenBranch->body = BindValueChain(*valueChain);
                HoistPhiLocals(
                    static_cast<int32_t>(valueChain->join), stopBlockId, currentBlockId, block.lpTail->instructionIndex, arm, nodes, definedBefore,
                    valueChain->headerValues.empty() ? std::numeric_limits<int32_t>::max() : valueChain->headerValues.front()->instructionIndex, passBody
                );
                nodes.insert(nodes.end(), arm->thenBranch->body.begin(), arm->thenBranch->body.end());
                m_definedRegisters.insert(static_cast<uint8_t>(valueChain->write->operands[0].value.reg));
                nextBlockId = valueChain->join;
                break;
            }

            if (block.ifStatementTrue.has_value() && block.ifStatementFalse.has_value()) {
                uint32_t trueIdx = block.ifStatementTrue.value();
                uint32_t falseIdx = block.ifStatementFalse.value();
                std::shared_ptr<Expression> trueCond;
                bool compoundTest = false;
                int32_t conditionTemp = -1;

                // coalesce `if a or b or c then BODY else ELSE` before merge analysis: as nested ifs,
                // FindMergeBlock mistakes the shared BODY for the merge and clobbers sibling branches.
                const auto booleanConstantTest = [&] {
                    if (!block.lpTail || (block.lpTail->operation != LiftedOperation::JUMPIF && block.lpTail->operation != LiftedOperation::JUMPIFNOT) ||
                        block.lpTail->operands.empty() || block.lpTail->operands[0].type != LiftedOperandType::Register)
                        return false;
                    const auto &tested = block.lpTail->operands[0];
                    const auto *definition = m_currentFunction->GetDefinition(tested);
                    if (!definition || definition->operands.size() < 2 ||
                        (definition->operation != LiftedOperation::LOAD && definition->operation != LiftedOperation::LOADNJUMP) ||
                        m_referenceCapturedValues.contains({static_cast<uint8_t>(tested.value.reg), tested.ssaVersion}))
                        return false;
                    const auto &source = definition->operands[1];
                    return source.type == LiftedOperandType::ImmediateBool ||
                           (source.type == LiftedOperandType::ImmediateConstant && ConstantAt(source.value.imm.k).kType == LUA_TBOOLEAN);
                }();
                if (auto orChain = DetectOrChain(currentBlockId, false);
                    orChain &&
                    std::ranges::none_of(
                        orChain->chainBlocks, [&](uint32_t id) { return id != currentBlockId && (id == stopBlockId || visited.contains(id)); }
                    ) &&
                    !std::ranges::contains(orChain->passedBlocks, stopBlockId)) {
                    orChain = DetectOrChain(currentBlockId);
                    trueCond = orChain->condition;
                    trueIdx = orChain->bodyIdx;
                    falseIdx = orChain->elseIdx;
                    compoundTest = true;
                    for (uint32_t cb : orChain->chainBlocks)
                        visited.insert(cb);
                } else {
                    trueCond = LiftCondition(block.lpTail);
                    for (const auto &operand : block.lpTail->operands)
                        if (const auto *tested = operand.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(operand) : nullptr;
                            tested && tested->instructionIndex < block.lpTail->instructionIndex && ShouldInline(tested) &&
                            (conditionTemp < 0 || operand.value.reg < conditionTemp))
                            conditionTemp = operand.value.reg;
                }

                uint32_t mergeIdx = FindMergeBlock(trueIdx, falseIdx);
                // Dead junk from the transform tier is guarded by a compile-time test whose dead
                // arm never converges: `LOADB true; JUMPIF` or `b <= a * a`. Lifting the dead arm
                // pulls the real program inside a branch that never runs, so follow the taken edge
                // instead. Real dead branches (`if not true then print("dead")`) converge at a join
                // or hold a call in the first dead block, and value expressions (`true and x`) feed
                // a phi, so none of them are folded.
                // A loop header's own conditional drives the iteration: following its constant edge
                // would skip the loop body or exit, so only a plain `if` inside a loop is folded.
                const bool loopConstantTest = booleanConstantTest && !m_loopExitStack.empty() && block.bType != BlockType::LoopHeader;
                if (((mergeIdx == InvalidBlockId && m_loopExitStack.empty()) || loopConstantTest) && block.lpTail && !block.lpTail->operands.empty()) {
                    const auto sharesEnclosingLoop = [&](uint32_t blockId) {
                        if (blockId >= m_loopsOfBlock.size() || currentBlockId >= m_loopsOfBlock.size())
                            return false;
                        // both lists are ascending loop indices
                        const auto &mine = m_loopsOfBlock[currentBlockId], &theirs = m_loopsOfBlock[blockId];
                        for (size_t i = 0, j = 0; i < mine.size() && j < theirs.size();) {
                            if (mine[i] == theirs[j])
                                return true;
                            mine[i] < theirs[j] ? ++i : ++j;
                        }
                        return false;
                    };
                    const auto blockOfInstruction = [&](const LiftedInstruction *instruction) -> uint32_t {
                        if (!m_currentFunction || !m_currentFunction->lpLiftedFunction)
                            return InvalidBlockId;
                        const auto *base = m_currentFunction->lpLiftedFunction->instructions.data();
                        const auto index = static_cast<size_t>(instruction - base);
                        return index < m_blockOfInstruction.size() ? static_cast<uint32_t>(m_blockOfInstruction[index]) : InvalidBlockId;
                    };
                    // the instruction a number comes from, none where a loop around both may write it again
                    const auto numberSource = [&](const LiftedOperand &operand) -> const LiftedInstruction * {
                        if (operand.type != LiftedOperandType::Register)
                            return nullptr;
                        const auto *definition = m_currentFunction->GetDefinition(operand);
                        if (definition == nullptr || definition->operands.empty() ||
                            m_referenceCapturedValues.contains({static_cast<uint8_t>(operand.value.reg), operand.ssaVersion}))
                            return nullptr;
                        const uint32_t definitionBlock = blockOfInstruction(definition);
                        return definitionBlock == InvalidBlockId || sharesEnclosingLoop(definitionBlock) ? nullptr : definition;
                    };
                    const auto loadedNumber = [&](const LiftedInstruction &load) -> std::optional<double> {
                        if ((load.operation != LiftedOperation::LOAD && load.operation != LiftedOperation::LOADNJUMP) || load.operands.size() < 2)
                            return std::nullopt;
                        const auto &source = load.operands[1];
                        if (source.type == LiftedOperandType::ImmediateInteger)
                            return static_cast<double>(source.value.imm.n);
                        if (source.type == LiftedOperandType::ImmediateConstant)
                            if (const auto &value = ConstantAt(source.value.imm.k); value.kType == LUA_TNUMBER)
                                return static_cast<double>(std::get<LuauNumber>(value.constantData));
                        return std::nullopt;
                    };
                    boost::unordered_flat_map<const LiftedInstruction *, std::optional<double>> numbers;
                    const auto constantNumber = [&](const LiftedOperand &operand) -> std::optional<double> {
                        const auto *asked = numberSource(operand);
                        if (!asked)
                            return std::nullopt;
                        for (std::vector<const LiftedInstruction *> pending{asked}; !pending.empty();) {
                            const auto *at = pending.back();
                            const bool computes =
                                (at->operation == LiftedOperation::MUL || at->operation == LiftedOperation::ADD || at->operation == LiftedOperation::SUB) &&
                                at->operands.size() > 2;
                            if (numbers.contains(at) || !computes) {
                                numbers.try_emplace(at, computes ? std::nullopt : loadedNumber(*at));
                                pending.pop_back();
                                continue;
                            }
                            const auto *left = numberSource(at->operands[1]), *right = numberSource(at->operands[2]);
                            if (left && right && (!numbers.contains(left) || !numbers.contains(right))) {
                                for (const auto *input : {left, right})
                                    if (!numbers.contains(input))
                                        pending.push_back(input);
                                continue;
                            }
                            std::optional<double> value;
                            if (left && right && numbers.at(left) && numbers.at(right)) {
                                const double a = *numbers.at(left), b = *numbers.at(right);
                                value = at->operation == LiftedOperation::MUL ? a * b : at->operation == LiftedOperation::ADD ? a + b : a - b;
                            }
                            numbers.emplace(at, value);
                            pending.pop_back();
                        }
                        return numbers.at(asked);
                    };
                    std::optional<bool> taken;
                    const auto constantBoolean = [&](const LiftedOperand &operand) -> std::optional<bool> {
                        if (operand.type != LiftedOperandType::Register)
                            return std::nullopt;
                        const auto *definition = m_currentFunction->GetDefinition(operand);
                        if (definition == nullptr || definition->operands.size() < 2 ||
                            (definition->operation != LiftedOperation::LOAD && definition->operation != LiftedOperation::LOADNJUMP) ||
                            m_referenceCapturedValues.contains({static_cast<uint8_t>(operand.value.reg), operand.ssaVersion}))
                            return std::nullopt;
                        const auto &source = definition->operands[1];
                        if (source.type == LiftedOperandType::ImmediateBool)
                            return source.value.imm.b;
                        if (source.type == LiftedOperandType::ImmediateConstant) {
                            const auto &value = ConstantAt(source.value.imm.k);
                            if (value.kType == LUA_TBOOLEAN)
                                return std::get<bool>(value.constantData);
                        }
                        return std::nullopt;
                    };
                    if (block.lpTail->operation == LiftedOperation::JUMPIF || block.lpTail->operation == LiftedOperation::JUMPIFNOT) {
                        if (const auto value = constantBoolean(block.lpTail->operands[0]))
                            taken = block.lpTail->operation == LiftedOperation::JUMPIF ? *value : !*value;
                    } else if (block.lpTail->operands.size() >= 3) {
                        const auto left = constantNumber(block.lpTail->operands[0]);
                        const auto right = constantNumber(block.lpTail->operands[2]);
                        if (left && right) {
                            switch (block.lpTail->operation) {
                            case LiftedOperation::JUMPIFLE:
                                taken = *left <= *right;
                                break;
                            case LiftedOperation::JUMPIFNOTLE:
                                taken = !(*left <= *right);
                                break;
                            case LiftedOperation::JUMPIFLT:
                                taken = *left < *right;
                                break;
                            case LiftedOperation::JUMPIFNOTLT:
                                taken = !(*left < *right);
                                break;
                            case LiftedOperation::JUMPIFEQ:
                                taken = *left == *right;
                                break;
                            case LiftedOperation::JUMPIFNOTEQ:
                                taken = *left != *right;
                                break;
                            default:
                                break;
                            }
                        }
                    }
                    // `true and x` is a boolean test whose value reaches a phi; a comparison test
                    // never carries a short-circuit value, so the phi guard only applies to booleans.
                    bool valueFeedsPhi = false;
                    if ((block.lpTail->operation == LiftedOperation::JUMPIF || block.lpTail->operation == LiftedOperation::JUMPIFNOT) &&
                        !block.lpTail->operands.empty())
                        valueFeedsPhi = m_currentFunction->IsConsumedByPhi(block.lpTail->operands[0]);
                    // A coalesced or-chain replaced the head's arm edges with the chain's body/else;
                    // the head's constant value no longer describes those edges, so following the
                    // "taken" edge here would jump into the middle of the lifted chain (dropping the
                    // terms before the body). Only fold a plain test's own edges.
                    const uint32_t liveCandidate = taken.value_or(false) ? trueIdx : falseIdx;
                    const uint32_t deadCandidate = taken.value_or(false) ? falseIdx : trueIdx;
                    // A constant test inside a loop is only followed when the dead block's values stay
                    // inside it. Skipping a block that defines a value used later drops the statement
                    // or declaration that introduced it, so later uses bind a global instead of the
                    // local (nasty1125 leaked `upv... = 0.0025`).
                    const auto blockDefinesEscapingValue = [&](uint32_t id) {
                        if (id >= m_currentFunction->basicBlocks.size())
                            return false;
                        const auto &candidate = m_currentFunction->basicBlocks[id];
                        for (const LiftedInstruction *instruction = candidate.lpHead; instruction && instruction <= candidate.lpTail; ++instruction) {
                            if (instruction->operands.empty() || instruction->operands[0].type != LiftedOperandType::Register)
                                continue;
                            const auto &defined = instruction->operands[0];
                            const auto users = m_currentFunction->users.find(SSARef{static_cast<uint8_t>(defined.value.reg), defined.ssaVersion});
                            if (users == m_currentFunction->users.end())
                                continue;
                            for (const LiftedInstruction *user : users->second)
                                if (user < candidate.lpHead || user > candidate.lpTail)
                                    return true;
                        }
                        return false;
                    };
                    const bool loopDeadEscapes = taken.has_value() && loopConstantTest && blockDefinesEscapingValue(deadCandidate);
                    if (taken.has_value() && !valueFeedsPhi && !compoundTest && !loopDeadEscapes) {
                        const uint32_t liveIdx = liveCandidate;
                        const uint32_t deadIdx = deadCandidate;
                        bool deadIsJunk = deadIdx < m_currentFunction->basicBlocks.size();
                        if (deadIsJunk) {
                            const auto &deadBlock = m_currentFunction->basicBlocks[deadIdx];
                            // Junk glue is an unconditional jump block; a return or another test is a
                            // real arm or the continuation, so never fold it away.
                            if (deadBlock.bTerminator != BlockTerminator::Unconditional)
                                deadIsJunk = false;
                            else
                                for (const LiftedInstruction *instruction = deadBlock.lpHead; instruction && instruction <= deadBlock.lpTail; ++instruction) {
                                    if (instruction->operation == LiftedOperation::CALL || instruction->operation == LiftedOperation::CALLFB ||
                                        CanOperationRaise(instruction->operation) || StaysAsStatement(instruction)) {
                                        deadIsJunk = false;
                                        break;
                                    }
                                    // stop at the control transfer: what it jumps into is not part of the arm
                                    if (instruction->operation == LiftedOperation::JUMP || instruction->operation == LiftedOperation::RETURN ||
                                        instruction->operation == LiftedOperation::JUMPIF || instruction->operation == LiftedOperation::JUMPIFNOT)
                                        break;
                                }
                        }
                        // A dead arm may be a chain of compile-time tests that always falls back onto
                        // the live edge. The dead edge never runs, so follow the live edge.
                        if (!deadIsJunk && deadIdx < m_currentFunction->basicBlocks.size()) {
                            // Only a dead edge that is the live edge's own sibling successor is safe to
                            // skip: the live block always lifts that successor, so no code (and no
                            // declaration) is lost. A merely reachable target can be entered by the
                            // walk along another path, so skipping it drops the statements that path
                            // introduced (nasty1125/1183/1597 leaked globals this way).
                            if (booleanConstantTest) {
                                const auto &liveBlock = m_currentFunction->basicBlocks[liveIdx];
                                deadIsJunk = std::ranges::find(liveBlock.successors, deadIdx) != liveBlock.successors.end();
                            }
                            if (!deadIsJunk) {
                                const auto &deadBlock = m_currentFunction->basicBlocks[deadIdx];
                                if (deadBlock.bType == BlockType::IfHeader && deadBlock.lpTail && deadBlock.ifStatementTrue.has_value() &&
                                    deadBlock.ifStatementFalse.has_value() && !deadBlock.lpTail->operands.empty()) {
                                    bool bodyPure = true;
                                    for (const LiftedInstruction *instruction = deadBlock.lpHead; instruction && instruction < deadBlock.lpTail; ++instruction)
                                        if (instruction->operation != LiftedOperation::NOP && instruction->operation != LiftedOperation::PHI &&
                                            instruction->operation != LiftedOperation::LOAD && instruction->operation != LiftedOperation::LOADNJUMP) {
                                            bodyPure = false;
                                            break;
                                        }
                                    if (bodyPure) {
                                        const auto *definition = m_currentFunction->GetDefinition(deadBlock.lpTail->operands[0]);
                                        std::optional<bool> deadValue;
                                        if (definition && definition->operands.size() >= 2 &&
                                            (definition->operation == LiftedOperation::LOAD || definition->operation == LiftedOperation::LOADNJUMP)) {
                                            const auto &source = definition->operands[1];
                                            if (source.type == LiftedOperandType::ImmediateBool)
                                                deadValue = source.value.imm.b;
                                            else if (source.type == LiftedOperandType::ImmediateInteger)
                                                deadValue = true; // any number is truthy in Lua
                                            else if (source.type == LiftedOperandType::ImmediateConstant) {
                                                const auto &constant = ConstantAt(source.value.imm.k);
                                                deadValue =
                                                    !(constant.kType == LUA_TNIL || (constant.kType == LUA_TBOOLEAN && !std::get<bool>(constant.constantData)));
                                            }
                                        }
                                        if (deadValue) {
                                            const bool deadTaken = deadBlock.lpTail->operation == LiftedOperation::JUMPIF ? *deadValue : !*deadValue;
                                            const uint32_t deadLive = deadTaken ? deadBlock.ifStatementTrue.value() : deadBlock.ifStatementFalse.value();
                                            // The dead chain's live target must be lifted from the live edge:
                                            // either it is that edge's sibling successor, or it is the next
                                            // constant test of the same compile-time chain.
                                            const auto &liveBlock = m_currentFunction->basicBlocks[liveIdx];
                                            const bool directTarget = std::ranges::find(liveBlock.successors, deadLive) != liveBlock.successors.end();
                                            bool chainContinues = false;
                                            if (deadLive < m_currentFunction->basicBlocks.size()) {
                                                const auto &next = m_currentFunction->basicBlocks[deadLive];
                                                if (next.lpTail &&
                                                    (next.lpTail->operation == LiftedOperation::JUMPIF ||
                                                     next.lpTail->operation == LiftedOperation::JUMPIFNOT) &&
                                                    !next.lpTail->operands.empty() && next.lpTail->operands[0].type == LiftedOperandType::Register) {
                                                    const auto *nextDefinition = m_currentFunction->GetDefinition(next.lpTail->operands[0]);
                                                    if (nextDefinition && nextDefinition->operands.size() >= 2 &&
                                                        (nextDefinition->operation == LiftedOperation::LOAD ||
                                                         nextDefinition->operation == LiftedOperation::LOADNJUMP)) {
                                                        const auto &nextSource = nextDefinition->operands[1];
                                                        chainContinues = nextSource.type == LiftedOperandType::ImmediateBool ||
                                                                         (nextSource.type == LiftedOperandType::ImmediateConstant &&
                                                                          ConstantAt(nextSource.value.imm.k).kType == LUA_TBOOLEAN);
                                                    }
                                                }
                                            }
                                            deadIsJunk = (directTarget || chainContinues || deadLive == liveIdx) &&
                                                         !m_currentFunction->IsConsumedByPhi(deadBlock.lpTail->operands[0]);
                                        }
                                    }
                                }
                            }
                        }
                        if (deadIsJunk) {
                            nextBlockId = liveIdx;
                            break;
                        }
                    }
                }
                mergeIdx = JoinOfArms(currentBlockId, trueIdx, falseIdx, stopBlockId, compoundTest);
                // a register an older local held is no reason to assign that one
                if (mergeIdx != InvalidBlockId)
                    for (const auto &phi : m_currentFunction->basicBlocks[mergeIdx].phiNodes) {
                        if (phi.operands.size() < 2 || phi.operands[0].type != LiftedOperandType::Register || !m_livePhis.contains(&phi))
                            continue;
                        const SSARef merged{static_cast<uint8_t>(phi.operands[0].value.reg), phi.operands[0].ssaVersion};
                        if (m_definedRegisters.contains(merged.regIndex) &&
                            (MergeOpensRecordedLocal(merged, currentBlockId, true) || MergeStandsAbove(merged, currentBlockId)))
                            nodes.push_back(
                                Fission::MakeShared<VariableDeclarationNode>(
                                    Fission::MakeShared<Identifier>(m_currentFunction->GetVarName(merged.regIndex, merged.version))
                                )
                            );
                    }

            auto ifStmt = Fission::MakeShared<IfStatementNode>();
                ifStmt->conditionTemp = conditionTemp;
                const bool threadedArm = !compoundTest && LeavesEmptyArm(block);
                const auto jumpOnly = [&](uint32_t id) {
                    const auto &arm = m_currentFunction->basicBlocks[id];
                    return arm.lpHead && arm.lpHead == arm.lpTail && arm.lpTail->operation == LiftedOperation::JUMP;
                };
                ifStmt->bArmJumped = threadedArm || (!compoundTest && (jumpOnly(trueIdx) || jumpOnly(falseIdx)));
                // Arms lift against the main visited set instead of a full copy per `if`
                // (quadratic on long if-chains): arm-added blocks stay afterwards, exactly like
                // the old copy-then-merge-back, while mergeIdx is only masked in and out so the
                // main walk still processes it after.
                const bool maskedMerge = mergeIdx != InvalidBlockId && visited.insert(mergeIdx).second;

                // snapshot regs declared BEFORE branches: HoistPhiLocals tests "already in outer scope?"
                // against this, not the post-branch set (branch assigns would wrongly suppress the hoist).
                const auto definedBeforeBranches = m_definedRegisters;
                boost::unordered_flat_set<int32_t> definedInFirst;

                // A return block that joins the arms renders once after the statement; mark it so an
                // arm that falls into it does not duplicate it.
                const uint32_t previousJoinReturnStop = m_joinReturnStop;
                m_joinReturnStop = mergeIdx != InvalidBlockId && mergeIdx < m_currentFunction->basicBlocks.size() &&
                                           m_currentFunction->basicBlocks[mergeIdx].bType == BlockType::Return
                                       ? mergeIdx
                                       : InvalidBlockId;

                if (mergeIdx == falseIdx) {
                    // a lone test both of whose edges meet reads as the source test, not as the jump that fails it
                    ifStmt->condition = trueIdx == falseIdx && !compoundTest ? InvertCondition(trueCond) : trueCond;
                    ifStmt->bEmptyElse = trueIdx == falseIdx && !compoundTest && LeavesEmptyArm(block);
                    auto arm = co_await LiftControlFlow(trueIdx, mergeIdx, visited);
                    if (trueIdx != falseIdx && !compoundTest && arm.size() == 1 && NodeCast<IfStatementNode>(arm.front()) && LeavesEmptyArm(block)) {
                        ifStmt->condition = InvertCondition(ifStmt->condition);
                        ifStmt->elseBranch = CreateBlock(arm);
                        arm.clear();
                    }
                    ifStmt->thenBranch = CreateBlock(arm);
                    StampArm(ifStmt->elseBranch ? ifStmt->elseBranch : ifStmt->thenBranch, trueIdx, falseIdx);
                } else if (mergeIdx == trueIdx) {
                    ifStmt->condition = InvertCondition(trueCond);

                    // iterative build for deep `if-elseif-...-else` where every link shares one merge target
                    // (compiler dispatch trees). probe the chain depth without mutating state; only take the
                    // iterative path past the recursion-safe threshold, keeping short cases on the recursive path.
                    constexpr uint32_t kChainProbeThreshold = 24;
                    auto probeChainDepth = [&](uint32_t startId, uint32_t stopId) -> uint32_t {
                        uint32_t depth = 0;
                        uint32_t cur = startId;
                        std::set<uint32_t> seen;
                        while (cur != InvalidBlockId && cur < m_currentFunction->basicBlocks.size() && !seen.contains(cur)) {
                            seen.insert(cur);
                            const auto &b = m_currentFunction->basicBlocks[cur];
                            if (b.bType != BlockType::IfHeader)
                                break;
                            if (!b.ifStatementTrue.has_value() || !b.ifStatementFalse.has_value())
                                break;
                            uint32_t bt = b.ifStatementTrue.value();
                            uint32_t bf = b.ifStatementFalse.value();
                            uint32_t bm = FindMergeBlock(bt, bf);
                            if (bm == InvalidBlockId) {
                                bool tR = (m_currentFunction->basicBlocks[bt].bType == BlockType::Return);
                                bool fR = (m_currentFunction->basicBlocks[bf].bType == BlockType::Return);
                                if (tR && !fR)
                                    bm = bf;
                                else if (!tR && fR)
                                    bm = bt;
                            }
                            // Require same merge target as outer mergeIdx; this is the deep dispatch
                            // pattern, not a generic if-then-elseif tree.
                            if (bm != stopId || bm != bt)
                                break;
                            ++depth;
                            cur = bf;
                        }
                        return depth;
                    };

                    if (probeChainDepth(falseIdx, mergeIdx) >= kChainProbeThreshold) {
                        IfStatementNode *parentIfRaw = ifStmt.get();
                        uint32_t chainBlockId = falseIdx;
                        uint32_t chainStopId = mergeIdx;
                        boost::unordered_flat_set<uint32_t> chainVisited = visited;
                        while (true) {
                            if (chainBlockId == InvalidBlockId || chainBlockId >= m_currentFunction->basicBlocks.size())
                                break;
                            if (!m_loopExitStack.empty() && chainBlockId == m_loopExitStack.back())
                                break;
                            const auto &chainBlock = m_currentFunction->basicBlocks[chainBlockId];
                            if (chainBlock.bType != BlockType::Return) {
                                if (chainBlockId == chainStopId || chainVisited.contains(chainBlockId))
                                    break;
                            }
                            if (chainBlock.bType != BlockType::IfHeader)
                                break;
                            if (!chainBlock.ifStatementTrue.has_value() || !chainBlock.ifStatementFalse.has_value())
                                break;
                            if (DetectBooleanMaterialization(chainBlockId, false).has_value())
                                break;
                            if (DetectOrChain(chainBlockId, false).has_value())
                                break;
                            uint32_t cTrueIdx = chainBlock.ifStatementTrue.value();
                            uint32_t cFalseIdx = chainBlock.ifStatementFalse.value();
                            uint32_t cMergeIdx = FindMergeBlock(cTrueIdx, cFalseIdx);
                            if (cMergeIdx == InvalidBlockId) {
                                bool t = (m_currentFunction->basicBlocks[cTrueIdx].bType == BlockType::Return);
                                bool f = (m_currentFunction->basicBlocks[cFalseIdx].bType == BlockType::Return);
                                if (t && !f)
                                    cMergeIdx = cFalseIdx;
                                else if (!t && f)
                                    cMergeIdx = cTrueIdx;
                            }
                            if (cMergeIdx != chainStopId || cMergeIdx != cTrueIdx)
                                break;
                            chainVisited.insert(chainBlockId);
                            auto chainStmts = LiftBlockInstructions(chainBlock);
                            auto newIf = Fission::MakeShared<IfStatementNode>();
                            newIf->condition = InvertCondition(LiftCondition(chainBlock.lpTail));
                            std::vector<std::shared_ptr<Statement>> blockBody;
                            blockBody.insert(blockBody.end(), chainStmts.begin(), chainStmts.end());
                            blockBody.push_back(newIf);
                            parentIfRaw->thenBranch = CreateBlock(blockBody);
                            parentIfRaw = newIf.get();
                            chainBlockId = cFalseIdx;
                        }
                        parentIfRaw->thenBranch = CreateBlock(co_await LiftControlFlow(chainBlockId, chainStopId, chainVisited));
                    } else {
                        auto arm = co_await LiftControlFlow(falseIdx, mergeIdx, visited);
                        if (!compoundTest && !arm.empty() && LeavesEmptyArm(block)) {
                            ifStmt->condition = InvertCondition(ifStmt->condition);
                            ifStmt->thenBranch = CreateBlock({});
                            ifStmt->elseBranch = CreateBlock(arm);
                            // a body inlined jumps the same way for its `if c then return end`
                            const auto &origins = m_currentFunction->lpLiftedFunction->inlineOrigin;
                            const auto at = static_cast<size_t>(block.lpTail->instructionIndex);
                            ifStmt->bEmptyThen = !m_holdsInlinedBodies && (at >= origins.size() || origins[at] < 0);
                        } else if (arm.size() == 1 && NodeCast<IfStatementNode>(arm.front()) &&
                            std::ranges::any_of(m_currentFunction->basicBlocks[falseIdx].predecessors, [&](uint32_t test) {
                                const auto &last = m_currentFunction->basicBlocks[test];
                                return last.lpTail && (LeavesEmptyArm(last) || JumpsPastEmptyArm(last, mergeIdx));
                            })) {
                            ifStmt->condition = InvertCondition(ifStmt->condition);
                            ifStmt->thenBranch = CreateBlock({});
                            ifStmt->elseBranch = CreateBlock(arm);
                        } else {
                            ifStmt->thenBranch = CreateBlock(arm);
                        }
                        StampArm(ifStmt->elseBranch ? ifStmt->elseBranch : ifStmt->thenBranch, falseIdx, trueIdx);
                    }
                } else {
                    const auto dispatchLink = [&](uint32_t id) {
                        if (id >= m_currentFunction->basicBlocks.size())
                            return false;
                        const auto &candidate = m_currentFunction->basicBlocks[id];
                        if (candidate.bType != BlockType::IfHeader || !candidate.ifStatementTrue || !candidate.ifStatementFalse ||
                            !candidate.phiNodes.empty() ||
                            FindMergeBlock(*candidate.ifStatementTrue, *candidate.ifStatementFalse) != static_cast<int32_t>(mergeIdx))
                            return false;
                        uint32_t arm = *candidate.ifStatementFalse;
                        while (arm != mergeIdx) {
                            if (arm >= m_currentFunction->basicBlocks.size())
                                return false;
                            const auto &part = m_currentFunction->basicBlocks[arm];
                            if ((part.bType != BlockType::Standard && part.bType != BlockType::Continue) || part.successors.size() != 1 ||
                                part.successors.front() <= arm)
                                return false;
                            arm = part.successors.front();
                        }
                        return *candidate.ifStatementTrue > id && *candidate.ifStatementTrue != mergeIdx;
                    };
                    uint32_t chainLength = 0, probe = currentBlockId;
                    while (chainLength < 24 && dispatchLink(probe)) {
                        ++chainLength;
                        probe = *m_currentFunction->basicBlocks[probe].ifStatementTrue;
                    }
                    std::vector<std::shared_ptr<Statement>> elseStmts;
                    if (chainLength == 24) {
                        ifStmt->condition = InvertCondition(trueCond);
                        ifStmt->thenBranch = CreateBlock(co_await LiftControlFlow(falseIdx, mergeIdx, visited));
                        auto parent = ifStmt;
                        uint32_t link = trueIdx;
                        while (dispatchLink(link)) {
                            visited.insert(link);
                            const auto &part = m_currentFunction->basicBlocks[link];
                            auto prefix = LiftBlockInstructions(part);
                            auto child = Fission::MakeShared<IfStatementNode>();
                            child->condition = InvertCondition(LiftCondition(part.lpTail));
                            child->thenBranch = CreateBlock(co_await LiftControlFlow(*part.ifStatementFalse, mergeIdx, visited));
                            prefix.push_back(child);
                            parent->elseBranch = CreateBlock(prefix);
                            parent = child;
                            link = *part.ifStatementTrue;
                        }
                        auto tail = co_await LiftControlFlow(link, mergeIdx, visited);
                        if (!tail.empty())
                            parent->elseBranch = CreateBlock(tail);
                    } else {
                        // arms without a join still end at the enclosing region, so reaching the latch lifts as `continue`
                        const uint32_t armStop = mergeIdx == InvalidBlockId && !m_loopExitStack.empty() ? stopBlockId : mergeIdx;
                        ifStmt->condition = (trueCond);
                        if (falseIdx < m_currentFunction->basicBlocks.size() && m_currentFunction->basicBlocks[falseIdx].bType == BlockType::IfHeader) {
                            elseStmts = co_await LiftControlFlow(falseIdx, armStop, visited);
                            definedInFirst = std::exchange(m_definedRegisters, definedBeforeBranches);
                            ifStmt->thenBranch = CreateBlock(co_await LiftControlFlow(trueIdx, armStop, visited));
                        } else {
                            ifStmt->thenBranch = CreateBlock(co_await LiftControlFlow(trueIdx, armStop, visited));
                            definedInFirst = std::exchange(m_definedRegisters, definedBeforeBranches);
                            elseStmts = co_await LiftControlFlow(falseIdx, armStop, visited);
                        }
                        // the arm the test falls into is the source's `then`; an or-chain's body can be that fallthrough itself
                        const auto *trueHead = m_currentFunction->basicBlocks[trueIdx].lpHead;
                        const auto *falseHead = m_currentFunction->basicBlocks[falseIdx].lpHead;
                        // a threaded jump the test fell into was the source's `then`, now the jump target
                        ifStmt->bFallthroughInElse = !threadedArm && (!compoundTest || !trueHead || !falseHead || falseHead->instructionIndex < trueHead->instructionIndex);
                    }
                    if (!elseStmts.empty()) {
                        ifStmt->elseBranch = CreateBlock(elseStmts);
                    }
                    if (chainLength != 24) {
                        const auto &blocks = m_currentFunction->basicBlocks;
                        const bool trueFirst = blocks[trueIdx].lpHead && blocks[falseIdx].lpHead && blocks[trueIdx].lpHead < blocks[falseIdx].lpHead;
                        StampArm(trueFirst ? ifStmt->thenBranch : ifStmt->elseBranch, trueFirst ? trueIdx : falseIdx, trueFirst ? falseIdx : trueIdx);
                    }

                    // only swap when there's an else to swap in; else-less empty-then would
                    // leave thenBranch null and feed a malformed node to the fold passes. An empty arm ahead of an
                    // `elseif` is the source's own.
                    if (ifStmt->thenBranch->body.empty() && ifStmt->elseBranch &&
                        !(ifStmt->elseBranch->body.size() == 1 && NodeCast<IfStatementNode>(ifStmt->elseBranch->body.front()))) {
                        std::swap(ifStmt->thenBranch, ifStmt->elseBranch);
                        ifStmt->condition = InvertCondition(trueCond);
                        ifStmt->bFallthroughInElse = false;
                    }
                }
                m_joinReturnStop = previousJoinReturnStop;

                // a latch phi fed only from inside this `if` belongs to it, though the latch also ends the loop body
                const bool latchJoinsOnlyThisIf =
                    mergeIdx == stopBlockId && isInnermostLatch(mergeIdx) &&
                    std::ranges::all_of(m_currentFunction->basicBlocks[mergeIdx].predecessors, [&](uint32_t pred) { return pred > currentBlockId; });
                HoistPhiLocals(
                    static_cast<int32_t>(mergeIdx), latchJoinsOnlyThisIf ? InvalidBlockId : stopBlockId, currentBlockId,
                    block.lpTail ? block.lpTail->instructionIndex : -1, ifStmt, nodes, definedBeforeBranches, std::numeric_limits<int32_t>::max(), passBody
                );
                const bool apart = HoistOutlivingLocals(currentBlockId, mergeIdx, *ifStmt, nodes);
                nodes.push_back(ifStmt);
                if (apart) {
                    if (!EndsInEndlessLoop(ifStmt->thenBranch)) {
                        std::swap(ifStmt->thenBranch, ifStmt->elseBranch);
                        ifStmt->condition = InvertCondition(ifStmt->condition);
                        ifStmt->bFallthroughInElse = false;
                    }
                    const auto rest = std::exchange(ifStmt->elseBranch, nullptr);
                    nodes.insert(nodes.end(), rest->body.begin(), rest->body.end());
                }

                // Undo the merge mask above (arm-added blocks intentionally stay). The old
                // copy-then-merge-back excluded mergeIdx the same way.
                if (maskedMerge)
                    visited.erase(mergeIdx);

                // where one arm leaves, the locals of the other that are read past the join stay open there
                for (const int32_t reg : definedInFirst)
                    if (!m_definedRegisters.contains(reg) && ArmLocalOutlives(currentBlockId, mergeIdx, reg))
                        m_definedRegisters.insert(reg);

                // Restore scope: a register written only inside the branches that does not survive to the
                // merge (it has no phi there) was a branch-local temporary. Drop it from m_definedRegisters
                // so a later instruction reusing that slot emits a fresh `local` instead of a bare assignment
                // -- otherwise the reused slot leaks to a global (a merge-block `NEWTABLE` into a slot that a
                // branch used as a call argument rendered `v2 = {}` with no `local`). Everything defined
                // before the branches and every register live across the merge (phi outputs, including those
                // HoistPhiLocals declared) is kept, so a value that must stay in an enclosing scope is
                // never re-declared.
                // Inside a loop, a register written in a branch can be live across the back-edge (read in a later
                // iteration) without a phi at this inner merge, so "no phi here" does not prove it is dead -- pruning it
                // would re-`local` a value that must persist across iterations. There every reader of what the branches
                // write has to stand in them.
                if (mergeIdx != InvalidBlockId && mergeIdx < m_currentFunction->basicBlocks.size()) {
                    // Erase in place: only registers added inside the branches (not in the pre-branch
                    // snapshot) that have no phi at the merge are dropped. Copying the whole defined-set
                    // here would be O(|defined|) allocation per `if` and explodes on flattened dispatch
                    // blocks (thousands of ifs sharing a large live-set), so build only the small phi
                    // survivor set and a small erase list.
                    const auto &mergePhis = m_currentFunction->basicBlocks[mergeIdx].phiNodes;
                    boost::unordered_flat_set<int32_t> survivesMerge;
                    survivesMerge.reserve(mergePhis.size());
                    for (const auto &phi : mergePhis)
                        if (!phi.operands.empty() && phi.operands[0].type == LiftedOperandType::Register)
                            survivesMerge.insert(phi.operands[0].value.reg);
                    std::vector<int32_t> branchTemps;
                    for (const auto reg : m_definedRegisters)
                        if (!definedBeforeBranches.contains(reg) && !survivesMerge.contains(reg) && !ArmLocalOutlives(currentBlockId, mergeIdx, reg) &&
                            ((m_loopExitStack.empty() && !m_capturedRegisters.contains(reg)) || ReadOnlyInArms(currentBlockId, mergeIdx, reg)))
                            branchTemps.push_back(reg);
                    for (const auto reg : branchTemps)
                        m_definedRegisters.erase(reg);
                }

                // don't fall through into the loop exit here (would inline post-loop code / emit a stray
                // break); it's the break target and is lifted once after the loop. A test both of whose ways leave still
                // leaves when it fails.
                const bool mergeIsLoopExit = !m_loopExitStack.empty() && mergeIdx == m_loopExitStack.back() && trueIdx != falseIdx;
                if (mergeIdx != InvalidBlockId && !mergeIsLoopExit)
                    nextBlockId = mergeIdx;

            } else {
                throw Fission::DecompilerError(std::format("B{} branches without both of its ways", currentBlockId));
            }
            break;
        }
        case BlockType::LoopHeader: {
            headsLiftedLoop = true;
            const size_t loopNodesStart = nodes.size();
            if (!counted) {
                const auto lifted = co_await LiftLoop(opens, visited);
                nodes.insert(nodes.end(), lifted.begin(), lifted.end());
                closeLoop(loopNodesStart, opens);
                nextBlockId = m_currentFunction->loopTable.loops[opens].follow.value_or(InvalidBlockId);
                break;
            }
            {
                const uint32_t latchIdx = m_currentFunction->loopTable.loops[opens].latch;
                const auto loopExit = m_currentFunction->loopTable.loops[opens].follow;
                uint32_t exitIdx = latchIdx;
                DeclareSharedCells(opens, nodes);
                std::optional<std::pair<uint32_t, std::string>> earlyForExit;
                std::optional<uint32_t> pastExit;
                if (block.loopExit) {
                    uint32_t natural = ResolveLoopExitFromLatch(m_currentFunction->basicBlocks, latchIdx, currentBlockId);
                    // a bare jump runs no code between the natural exit and the one a threaded break takes
                    for (int hops = 0; hops < 8 && natural != InvalidBlockId && natural != *block.loopExit; ++hops) {
                        const auto &exitBlock = m_currentFunction->basicBlocks[natural];
                        if (exitBlock.lpHead != exitBlock.lpTail || !exitBlock.lpTail || exitBlock.lpTail->operation != LiftedOperation::JUMP ||
                            exitBlock.successors.size() != 1)
                            break;
                        natural = exitBlock.successors.front();
                    }
                    // a jump past the natural exit's code (an inlined `return`) joins it later; breaks to the natural exit stay plain
                    if (natural != InvalidBlockId && natural == *block.loopExit) {
                        uint32_t past = InvalidBlockId;
                        bool ambiguous = false;
                        for (uint32_t id = currentBlockId + 1; id < latchIdx && !ambiguous; ++id)
                            for (const uint32_t successor : m_currentFunction->basicBlocks[id].successors)
                                if (successor > latchIdx && successor != natural && successor != past &&
                                    CanReach(natural, successor, currentBlockId, {currentBlockId})) {
                                    ambiguous = past != InvalidBlockId;
                                    past = successor;
                                }
                        if (past != InvalidBlockId && !ambiguous)
                            pastExit = past;
                    }
                    const uint32_t joinExit = pastExit.value_or(*block.loopExit);
                    if (natural != InvalidBlockId && natural != joinExit) {
                        std::string name = std::format("__fission_early_for_{}", currentBlockId);
                        for (int suffix = 2; IsNameTaken(name); ++suffix)
                            name = std::format("__fission_early_for_{}_{}", currentBlockId, suffix);
                        earlyForExit = std::make_pair(natural, name);
                        const auto flag = Fission::MakeShared<Identifier>(name);
                        flag->bTemporary = true;
                        nodes.push_back(
                            Fission::MakeShared<VariableDeclarationNode>(
                                Fission::MakeShared<IdentifierExpressionNode>(flag), Fission::MakeShared<BooleanLiteralNode>(false)
                            )
                        );
                        for (const auto &phi : m_currentFunction->basicBlocks[joinExit].phiNodes) {
                            if (phi.operands.empty() || phi.operands[0].type != LiftedOperandType::Register)
                                continue;
                            const SSARef merged{static_cast<uint8_t>(phi.operands[0].value.reg), phi.operands[0].ssaVersion};
                            const bool held = m_definedRegisters.contains(merged.regIndex);
                            bool early = false, normal = false;
                            const LiftedOperand *older = nullptr;
                            for (size_t inputIndex = 1; inputIndex < phi.operands.size(); ++inputIndex) {
                                const auto &input = phi.operands[inputIndex];
                                const auto *definition = input.type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(input) : nullptr;
                                const int32_t origin = definition ? DefinitionBlock(definition) : -1;
                                const bool ranOut = BlockDominates(static_cast<int32_t>(natural), origin);
                                normal |= ranOut;
                                early |=
                                    !ranOut && origin != static_cast<int32_t>(currentBlockId) && BlockDominates(static_cast<int32_t>(currentBlockId), origin);
                                if (definition && BlockDominates(origin, static_cast<int32_t>(currentBlockId)))
                                    older = &input;
                            }
                            // a way out of the loop goes on with what the register held ahead of it
                            const bool keeps = normal && !early && !held && older && m_livePhis.contains(&phi);
                            if (keeps)
                                if (const auto *value = m_currentFunction->GetDefinition(*older); value->operation != LiftedOperation::LOAD ||
                                                                                                  value->operands.size() < 2 ||
                                                                                                  value->operands[1].type == LiftedOperandType::Register)
                                    throw Fission::DecompilerError(
                                        std::format("B{} reads R{} from ahead of the loop at B{}", joinExit, merged.regIndex, currentBlockId)
                                    );
                            if (keeps || (early && normal && (!held || MergeOpensRecordedLocal(merged, currentBlockId)))) {
                                const auto opened =
                                    Fission::MakeShared<Identifier>(m_currentFunction->GetVarName(phi.operands[0].value.reg, phi.operands[0].ssaVersion));
                                nodes.push_back(
                                    keeps ? Fission::MakeShared<VariableDeclarationNode>(
                                                Fission::MakeShared<IdentifierExpressionNode>(opened), LiftExpression(*older)
                                            )
                                          : Fission::MakeShared<VariableDeclarationNode>(opened)
                                );
                                m_definedRegisters.insert(merged.regIndex);
                                if (!held)
                                    m_hoistedRegisters.insert(merged.regIndex);
                            }
                        }
                    }
                }

                if (m_currentFunction->loopTable.loops[opens].kind == Fission::LoopInfo::Kind::Numeric) {
                    // a numeric-for's body is the FORNPREP fall-through; the other successor (the prep's
                    // jump target) is the skip/exit taken when the range is empty. picking "any successor
                    // != latch" breaks an EMPTY-bodied for: the fall-through IS the FORNLOOP latch, so that
                    // heuristic grabs the skip-target instead and lifts whatever follows the loop as its
                    // body (mis-nesting + a missing `end`). use the fall-through; if it is the latch the
                    // body is correctly empty.
                    uint32_t bodyIdx = InvalidBlockId;
                    const LiftedInstruction *fallThrough = block.lpTail + 1;
                    for (auto succ : block.successors) {
                        if (succ < m_currentFunction->basicBlocks.size() && m_currentFunction->basicBlocks[succ].lpHead == fallThrough) {
                            bodyIdx = succ;
                            break;
                        }
                    }
                    if (bodyIdx == InvalidBlockId) // defensive: malformed header without a fall-through successor
                        for (auto succ : block.successors) {
                            if (succ != block.loopLatch.value_or(InvalidBlockId)) {
                                bodyIdx = succ;
                                break;
                            }
                        }
                    if (pastExit)
                        exitIdx = *pastExit;
                    else if (loopExit)
                        exitIdx = *loopExit;
                    else if (
                        block.loopLatch.has_value() && *block.loopLatch < m_currentFunction->basicBlocks.size() &&
                        !m_currentFunction->basicBlocks[*block.loopLatch].predecessors.empty()
                    ) {
                        uint32_t resolved = ResolveLoopExitFromLatch(m_currentFunction->basicBlocks, *block.loopLatch, block.dwBlockId);
                        boost::unordered_flat_set<uint32_t> exitChain;
                        // a jump bridge that is this region's stop ends the chain, or the walk runs past the merge
                        while (resolved < m_currentFunction->basicBlocks.size() && resolved != stopBlockId) {
                            if (!exitChain.insert(resolved).second) {
                                resolved = InvalidBlockId;
                                break;
                            }
                            const auto &candidate = m_currentFunction->basicBlocks[resolved];
                            if (candidate.bTerminator != BlockTerminator::Unconditional || !candidate.lpTail || candidate.lpHead != candidate.lpTail ||
                                candidate.lpTail->operation != LiftedOperation::JUMP || candidate.successors.size() != 1)
                                break;
                            resolved = candidate.successors.front();
                        }
                        if (resolved != InvalidBlockId)
                            exitIdx = resolved;
                    } else {
                        // a body that always breaks leaves FORNLOOP unreachable; the prep's skip target is then the only exit
                        for (const auto succ : block.successors)
                            if (succ != bodyIdx)
                                exitIdx = succ;
                    }

                    // a body writing the hidden limit/step/index registers has no `for` spelling; lower to `while`.
                    // a second latch predecessor is a `continue`, which would skip the explicit increment.
                    std::array<bool, 3> controlWritten{};
                    const int controlBase = block.lpTail->operands[0].value.reg;
                    boost::unordered_flat_set<uint32_t> loopBlocks;
                    if (!earlyForExit && bodyIdx != latchIdx && latchIdx < m_currentFunction->basicBlocks.size() &&
                        m_currentFunction->basicBlocks[latchIdx].predecessors.size() <= 2) {
                        loopBlocks = NaturalLoopBlocks(m_currentFunction->basicBlocks, block.dwBlockId, latchIdx);
                        controlWritten = LoopControlWrites(m_currentFunction->basicBlocks, loopBlocks, block.dwBlockId, latchIdx, controlBase);
                    }
                    // a back edge testing another register window repeats on its own registers, not on the header's
                    const LiftedInstruction *shiftedLatch = nullptr;
                    if (latchIdx < m_currentFunction->basicBlocks.size())
                        if (const auto *tail = m_currentFunction->basicBlocks[latchIdx].lpTail; tail && tail->operation == LiftedOperation::FORNLOOP &&
                                                                                                 tail->operands.size() > 1 && tail->operands[1].value.imm.n != 0 &&
                                                                                                 tail->operands[0].value.reg != controlBase)
                            shiftedLatch = tail;
                    if (shiftedLatch && (loopBlocks.empty() || !m_currentFunction->implicitUses.contains(shiftedLatch) ||
                                         m_currentFunction->implicitUses.at(shiftedLatch).size() < 3))
                        throw Fission::DecompilerError("numeric loop back edge on a shifted register window has no loop spelling");
                    const bool lowerToWhile = shiftedLatch || std::ranges::any_of(controlWritten, std::identity{});
                    const bool limitWasDefined = m_definedRegisters.contains(controlBase), stepWasDefined = m_definedRegisters.contains(controlBase + 1);

                    auto forNode = Fission::MakeShared<ForNumericNode>();
                    auto forPrepInst = block.lpTail;
                    int32_t limitVer = -1, stepVer = -1, startVer = -1;

                    if (this->m_currentFunction->implicitUses.contains(forPrepInst)) {
                        const auto &impl = this->m_currentFunction->implicitUses.at(forPrepInst);
                        if (impl.size() >= 3) {
                            limitVer = impl[0];
                            stepVer = impl[1];
                            startVer = impl[2];
                        }
                    }

                    int baseReg = block.lpTail->operands[0].value.reg;
                    const int32_t loopVariableReg = baseReg + 2;
                    const bool loopVariableWasDefined = m_definedRegisters.contains(loopVariableReg);
                    bool kept = false;
                    const std::string startValueName = m_currentFunction->GetVarName(loopVariableReg, startVer);
                    // name the loop var once up-front so body/header/SSA map agree. LiftExpression would
                    // resolve it to the inlined LOADN constant -> broken `for 1 = 1, ..., 1 do` (InfiniteYield).
                    const std::string loopVarName = LoopDebugName(loopVariableReg, forPrepInst->instructionIndex).value_or(std::format("i_{}", baseReg + 2));
                    {
                        LiftedOperand op;
                        {
                            PinnedRegisterScope pin(this, {baseReg + 2, startVer});

                            this->m_currentFunction->SetVariableName(baseReg + 2, startVer, loopVarName);
                            if (const auto merges = Phis().byOutput.find(static_cast<uint8_t>(loopVariableReg)); merges != Phis().byOutput.end())
                                for (const auto &[scopeId, phi] : merges->second)
                                    if (scopeId > block.dwBlockId && scopeId <= latchIdx && phi->operands[0].type == LiftedOperandType::Register)
                                        m_currentFunction->SetVariableName(loopVariableReg, phi->operands[0].ssaVersion, loopVarName);
                            // expose this loop's exit so body branches to it become `break` (real exit only).
                            const bool hasBreakTarget = exitIdx != InvalidBlockId && exitIdx != latchIdx;
                            m_loopExitStack.push_back(hasBreakTarget ? exitIdx : InvalidBlockId);
                            if (earlyForExit) {
                                m_earlyForExits.emplace_back(exitIdx, earlyForExit->second);
                                m_earlyForExits.emplace_back(earlyForExit->first, std::string{});
                            }
                            const auto definedBeforeLoopBody = m_definedRegisters;
                            if (lowerToWhile) {
                                NameLoopControlVersions(loopBlocks, controlBase, {"limit", "step", loopVarName});
                                for (int r = controlBase; r <= controlBase + 2; ++r)
                                    m_definedRegisters.insert(r);
                            }
                            m_openLoops.push_back(opens);
                            forNode->lpLoopBody = CreateBlock(co_await LiftControlFlow(bodyIdx, *block.loopLatch, visited));
                            m_openLoops.pop_back();
                            m_definedRegisters = definedBeforeLoopBody;
                            m_loopExitStack.pop_back();
                            if (earlyForExit)
                                m_earlyForExits.resize(m_earlyForExits.size() - 2);

                            // use the body's string, not LiftExpression (may inline a LOAD const). route via
                            // ResolveVariableName so its m_definedRegisters bookkeeping still runs.
                            {
                                LiftedOperand idOp{};
                                idOp.type = LiftedOperandType::Register;
                                idOp.value.reg = baseReg + 2;
                                idOp.ssaVersion = startVer;
                                const auto resolved = ResolveVariableName(idOp);
                                forNode->loopVariable =
                                    Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(resolved.empty() ? loopVarName : resolved));
                            }
                            m_currentFunction->SetVariableName(loopVariableReg, startVer, startValueName);

                            this->m_currentFunction->ClearVersionName(
                                baseReg, block.lpTail->operands[0].ssaVersion
                            ); // clear v name or else it will not do anything good.
                        }
                        // start/limit/step may be phi outputs (FORNLOOP writes R(A+2) in the latch). trace
                        // the phi to the pre-header LOAD to inline the const (ShouldInline refuses phi-consumed).
                        auto liftLoopValue = [&](int reg, int32_t ver) -> std::shared_ptr<Expression> {
                            auto makeKey = [](int r, int32_t v) {
                                LiftedOperand k{};
                                k.type = LiftedOperandType::Register;
                                k.value.reg = static_cast<uint8_t>(r);
                                k.ssaVersion = v;
                                return k;
                            };
                            int32_t effectiveVer = ver;
                            auto *def = m_currentFunction->GetDefinition(makeKey(reg, ver));
                            const bool headerPhi = std::ranges::any_of(block.phiNodes, [&](const LiftedInstruction &phi) { return &phi == def; });
                            if (headerPhi && def->operands.size() >= 2)
                                if (const int32_t entry = SoleEntryVersion(block, *def); entry >= 0)
                                    effectiveVer = entry;
                            auto *effDef = m_currentFunction->GetDefinition(makeKey(reg, effectiveVer));
                            if (effDef && effDef->operation == LiftedOperation::LOAD) {
                                m_emission.MarkEmitted(effDef->instructionIndex);
                                auto &valOp = effDef->operands[1];
                                if (valOp.type != LiftedOperandType::Register)
                                    return LiftExpression(valOp);
                            }
                            LiftedOperand lop;
                            lop.type = LiftedOperandType::Register;
                            lop.value.reg = reg;
                            lop.ssaVersion = effectiveVer;
                            // The start/limit/step expression is materialised into the `for i = a, b, c`
                            // header here. If its def is an effectful CALL (`for i = 1, f(), 1`), that call
                            // is ALSO in the pre-header block and would be emitted a second time as its own
                            // statement; running its side effects twice. Mark it processed so the block
                            // lifter skips it. Restricted to single-use calls: a pure read is idempotent
                            // (no double-effect to suppress) and marking one processed drops a declaration a
                            // later use needs (regressing decl-placement / forward references).
                            // The bound may be the call directly, or a `MOVE Rbound, Rcall` copy of it (the
                            // compiler stages start/limit/step into consecutive registers). Follow the MOVE
                            // chain to the underlying effectful call so it is suppressed at its real site.
                            const LiftedInstruction *rootDef = effDef;
                            for (int g = 0; g < 8 && rootDef && rootDef->operation == LiftedOperation::MOVE && rootDef->operands.size() >= 2 &&
                                            rootDef->operands[1].type == LiftedOperandType::Register;
                                 ++g) {
                                const auto *nxt = m_currentFunction->GetDefinition(rootDef->operands[1]);
                                if (!nxt || nxt == rootDef)
                                    break;
                                rootDef = nxt;
                            }
                            // The bound may be a call, or a `MOVE Rbound, Rcall` copy of one, inlined into the
                            // `for i = a, b, c` header. If that call is also emitted as its own statement it runs
                            // twice, doubling its side effects. Suppress the statement, but ONLY for effectful
                            // calls whose result feeds nothing but the for-header (FOR*PREP/FOR*LOOP re-read the
                            // bound each iteration, plus a staging MOVE); a use elsewhere needs the local, and
                            // suppressing plain reads/other defs regresses declaration placement.
                            const bool effectfulCall =
                                rootDef && (rootDef->operation == LiftedOperation::CALL || rootDef->operation == LiftedOperation::CALLFB ||
                                            rootDef->operation == LiftedOperation::NAMECALL || rootDef->operation == LiftedOperation::NAMECALLUDATA);
                            if (effectfulCall && !rootDef->operands.empty() && rootDef->operands[0].type == LiftedOperandType::Register) {
                                bool safe = m_currentFunction->IsSingleUse(rootDef->operands[0]);
                                if (!safe) {
                                    safe = true;
                                    if (auto it = m_currentFunction->users.find(
                                            SSARef{static_cast<uint8_t>(rootDef->operands[0].value.reg), rootDef->operands[0].ssaVersion}
                                        );
                                        it != m_currentFunction->users.end())
                                        for (const auto *u : it->second) {
                                            const auto uo = u->operation;
                                            if (uo != LiftedOperation::MOVE && uo != LiftedOperation::FORNPREP && uo != LiftedOperation::FORNLOOP &&
                                                uo != LiftedOperation::FORGPREP && uo != LiftedOperation::FORGPREP_NEXT &&
                                                uo != LiftedOperation::FORGPREP_INEXT && uo != LiftedOperation::FORGLOOP) {
                                                safe = false;
                                                break;
                                            }
                                        }
                                }
                                if (safe)
                                    m_emission.MarkEmitted(rootDef->instructionIndex);
                            }
                            // Same hazard for a NON-call computed bound (index/arith/`not <read>`): when its def
                            // lives in an already-lifted pre-header block it is emitted THERE as `local vN = <expr>`,
                            // and force-inlining it into the `for i = <expr>, ...` header would render a second copy
                            // whose index/arith metamethod re-runs (SEM_DIVERGE for-bound cluster). Mark it processed
                            // so the header references that local by name (this runs AFTER the pre-header emit, so the
                            // decl survives; unlike the FORNPREP pre-pass, which would suppress it and dangle). Gated
                            // on: raising read / `not`, emitted as a statement (!ShouldInline), sitting OUTSIDE the
                            // header block, and feeding nothing but loop machinery (a staging MOVE, prep/loop reads,
                            // or this loop's own variable phi). A single-block bound (`for i = 1, #t`) stays inlined.
                            if (!effectfulCall && rootDef && (CanOperationRaise(rootDef->operation) || rootDef->operation == LiftedOperation::NOT) &&
                                !rootDef->operands.empty() && rootDef->operands[0].type == LiftedOperandType::Register && block.lpHead && block.lpTail &&
                                (rootDef->instructionIndex < block.lpHead->instructionIndex || rootDef->instructionIndex > block.lpTail->instructionIndex) &&
                                !ShouldInline(rootDef)) {
                                bool safe = true;
                                if (auto it = m_currentFunction->users.find(
                                        SSARef{static_cast<uint8_t>(rootDef->operands[0].value.reg), rootDef->operands[0].ssaVersion}
                                    );
                                    it != m_currentFunction->users.end())
                                    for (const auto *u : it->second) {
                                        const auto uo = u->operation;
                                        if (uo != LiftedOperation::MOVE && uo != LiftedOperation::PHI && uo != LiftedOperation::FORNPREP &&
                                            uo != LiftedOperation::FORNLOOP && uo != LiftedOperation::FORGPREP && uo != LiftedOperation::FORGPREP_NEXT &&
                                            uo != LiftedOperation::FORGPREP_INEXT && uo != LiftedOperation::FORGLOOP) {
                                            safe = false;
                                            break;
                                        }
                                    }
                                else
                                    safe = false;
                                if (safe)
                                    m_emission.MarkEmitted(rootDef->instructionIndex);
                            }
                            return LiftExpression(lop);
                        };

                        forNode->startVariable = liftLoopValue(baseReg + 2, startVer);
                        kept = KeepLoopVariable(
                            m_currentFunction->loopTable.loops[opens], static_cast<uint8_t>(loopVariableReg), forNode->loopVariable, forNode->lpLoopBody->body,
                            nodes
                        );
                        forNode->maxIncreased = liftLoopValue(baseReg, limitVer);
                        forNode->increaseBy = liftLoopValue(baseReg + 1, stepVer);
                    }
                    // a FORNPREP whose skip lands on its own fall-through enters the body once whatever the range
                    const auto &liftedStream = m_currentFunction->lpLiftedFunction->instructions;
                    const size_t prepIndex = forPrepInst->instructionIndex;
                    if (forPrepInst->operands.size() > 1 && forPrepInst->operands[1].value.imm.n == 1 && prepIndex + 1 < liftedStream.size() &&
                        !(liftedStream[prepIndex + 1].operation == LiftedOperation::FORNLOOP && !liftedStream[prepIndex + 1].operands.empty() &&
                          liftedStream[prepIndex + 1].operands[0].value.reg == baseReg)) {
                        auto number = [](const std::shared_ptr<Expression> &value) -> std::optional<double> {
                            if (const auto literal = NodeCast<NumberLiteralNode>(value))
                                return literal->value;
                            return std::nullopt;
                        };
                        const auto start = number(forNode->startVariable), limit = number(forNode->maxIncreased), step = number(forNode->increaseBy);
                        if (lowerToWhile || !start || !limit || !step || *step == 0)
                            throw Fission::DecompilerError("numeric loop forced past its range check has no for spelling");
                        // a one-pass widening: later passes still stop at the original limit
                        const bool reaches = *step > 0 ? *start <= *limit : *limit <= *start;
                        if (!reaches)
                            forNode->maxIncreased = Fission::MakeShared<NumberLiteralNode>(*start);
                    }
                    nodes.insert(nodes.end(), stmts.begin(), stmts.end());
                    if (lowerToWhile) {
                        auto scope = Fission::MakeShared<BlockStatementNode>();
                        scope->bEmitAsDoBlock = true;
                        auto name = [](const std::string &text) { return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(text)); };
                        const std::string indexName = loopVarName;
                        scope->body.push_back(Fission::MakeShared<VariableDeclarationNode>(name(indexName), forNode->startVariable));
                        // an unwritten literal bound stays inline; anything else is copied once, as FORNPREP does
                        auto bound = [&](const std::shared_ptr<Expression> &value, bool written, const char *local) -> std::function<std::shared_ptr<Expression>()> {
                            if (!written && value && value->nodeKind == ASTNodeKind::LiteralValue &&
                                std::static_pointer_cast<LiteralNode>(value)->literalKind == LiteralNodeKind::Number) {
                                const double number = std::static_pointer_cast<NumberLiteralNode>(value)->value;
                                return [number] { return Fission::MakeShared<NumberLiteralNode>(number); };
                            }
                            scope->body.push_back(Fission::MakeShared<VariableDeclarationNode>(name(local), value));
                            return [&name, text = std::string(local)] { return name(text); };
                        };
                        const int windowWrite = shiftedLatch ? shiftedLatch->operands[0].value.reg + 2 - controlBase : -1;
                        const auto limitExpr = bound(forNode->maxIncreased, controlWritten[0] || windowWrite == 0, "limit");
                        const auto stepExpr = bound(forNode->increaseBy, controlWritten[1] || windowWrite == 1, "step");
                        // FORNLOOP adds step to the index, then repeats while step > 0 ? index <= limit : limit <= index
                        auto rangeTest = [](const std::shared_ptr<Expression> &limit, const std::shared_ptr<Expression> &step,
                                            const std::shared_ptr<Expression> &index) -> std::shared_ptr<Expression> {
                            auto up = Fission::MakeShared<BinaryExpressionNode>("<=", index, limit);
                            auto down = Fission::MakeShared<BinaryExpressionNode>("<=", CloneExpression(limit), CloneExpression(index));
                            if (const auto literal = NodeCast<NumberLiteralNode>(step))
                                return literal->value > 0 ? std::shared_ptr<Expression>(up) : std::shared_ptr<Expression>(down);
                            return Fission::MakeShared<IfExpressionNode>(
                                Fission::MakeShared<BinaryExpressionNode>(">", step, Fission::MakeShared<NumberLiteralNode>(0.0)), up, down
                            );
                        };
                        if (shiftedLatch) {
                            // a `continue` would skip the back edge's own step and test
                            const auto continues = [](this const auto &self, const std::shared_ptr<BlockStatementNode> &block) -> bool {
                                for (const auto &statement : block ? block->body : std::vector<std::shared_ptr<Statement>>{}) {
                                    if (NodeCast<ContinueStatementNode>(statement))
                                        return true;
                                    if (const auto nested = NodeCast<BlockStatementNode>(statement); nested && self(nested))
                                        return true;
                                    if (const auto branch = NodeCast<IfStatementNode>(statement); branch && (self(branch->thenBranch) || self(branch->elseBranch)))
                                        return true;
                                }
                                return false;
                            };
                            if (continues(forNode->lpLoopBody))
                                throw Fission::DecompilerError("numeric loop back edge on a shifted register window is reached by a continue");
                            const auto &windowVersions = m_currentFunction->implicitUses.at(shiftedLatch);
                            auto windowValue = [&](int slot) -> std::shared_ptr<Expression> {
                                const int reg = shiftedLatch->operands[0].value.reg + slot;
                                if (reg == controlBase)
                                    return limitExpr();
                                if (reg == controlBase + 1)
                                    return stepExpr();
                                if (reg == controlBase + 2)
                                    return name(indexName);
                                LiftedOperand operand{};
                                operand.type = LiftedOperandType::Register;
                                operand.value.reg = static_cast<uint8_t>(reg);
                                operand.ssaVersion = windowVersions[slot];
                                auto value = LiftExpression(operand);
                                if (!NodeCast<IdentifierExpressionNode>(value) && !(slot < 2 && NodeCast<NumberLiteralNode>(value)))
                                    throw Fission::DecompilerError("numeric loop back edge on a shifted register window reads an unnamed register");
                                return value;
                            };
                            const auto windowLimit = windowValue(0), windowStep = windowValue(1), windowIndex = windowValue(2);
                            auto body = forNode->lpLoopBody ? forNode->lpLoopBody : Fission::MakeShared<BlockStatementNode>();
                            body->body.push_back(Fission::MakeShared<CompoundBinaryExpressionNode>("+", windowIndex, windowStep));
                            auto repeat = Fission::MakeShared<RepeatStatementNode>();
                            repeat->body = body;
                            repeat->condition = Fission::MakeShared<UnaryExpressionNode>(
                                "not", rangeTest(CloneExpression(windowLimit), CloneExpression(windowStep), CloneExpression(windowIndex))
                            );
                            auto entry = Fission::MakeShared<IfStatementNode>();
                            auto initial = [](const std::shared_ptr<Expression> &value, const auto &bound) {
                                return NodeCast<NumberLiteralNode>(value) ? CloneExpression(value) : bound();
                            };
                            entry->condition = rangeTest(initial(forNode->maxIncreased, limitExpr), initial(forNode->increaseBy, stepExpr), name(indexName));
                            entry->thenBranch = Fission::MakeShared<BlockStatementNode>();
                            entry->thenBranch->body.push_back(repeat);
                            scope->body.push_back(entry);
                        } else {
                        auto ascending = [&] { return Fission::MakeShared<BinaryExpressionNode>("<=", name(indexName), limitExpr()); };
                        auto descending = [&] { return Fission::MakeShared<BinaryExpressionNode>(">=", name(indexName), limitExpr()); };
                        auto whileNode = Fission::MakeShared<WhileStatementNode>();
                        const auto stepProbe = stepExpr();
                        if (stepProbe->nodeKind == ASTNodeKind::LiteralValue)
                            whileNode->condition = std::static_pointer_cast<NumberLiteralNode>(stepProbe)->value > 0 ? ascending() : descending();
                        else {
                            auto zero = [] { return Fission::MakeShared<NumberLiteralNode>(0.0); };
                            whileNode->condition = Fission::MakeShared<BinaryExpressionNode>(
                                "or", Fission::MakeShared<BinaryExpressionNode>("and", Fission::MakeShared<BinaryExpressionNode>(">", stepExpr(), zero()), ascending()),
                                Fission::MakeShared<BinaryExpressionNode>("and", Fission::MakeShared<BinaryExpressionNode>("<=", stepExpr(), zero()), descending())
                            );
                        }
                        whileNode->body = forNode->lpLoopBody ? forNode->lpLoopBody : Fission::MakeShared<BlockStatementNode>();
                        if (stepProbe->nodeKind == ASTNodeKind::LiteralValue && std::static_pointer_cast<NumberLiteralNode>(stepProbe)->value < 0)
                            whileNode->body->body.push_back(Fission::MakeShared<CompoundBinaryExpressionNode>(
                                "-", name(indexName), Fission::MakeShared<NumberLiteralNode>(-std::static_pointer_cast<NumberLiteralNode>(stepProbe)->value)
                            ));
                        else
                            whileNode->body->body.push_back(Fission::MakeShared<CompoundBinaryExpressionNode>("+", name(indexName), stepExpr()));
                        scope->body.push_back(whileNode);
                        }
                        nodes.push_back(scope);
                        if (!limitWasDefined)
                            m_definedRegisters.erase(controlBase);
                        if (!stepWasDefined)
                            m_definedRegisters.erase(controlBase + 1);
                    } else {
                        // a FORNLOOP jumping to its own successor never repeats the body: it runs once past the prep check
                        const auto *latchTail = latchIdx < m_currentFunction->basicBlocks.size() ? m_currentFunction->basicBlocks[latchIdx].lpTail : nullptr;
                        if (latchTail && latchTail->operation == LiftedOperation::FORNLOOP && latchTail->operands.size() > 1 && bodyIdx != latchIdx &&
                            latchTail->operands[1].value.imm.n == 0) {
                            if (!forNode->lpLoopBody)
                                forNode->lpLoopBody = Fission::MakeShared<BlockStatementNode>();
                            forNode->lpLoopBody->body.push_back(Fission::MakeShared<BreakStatementNode>());
                        }
                        nodes.push_back(forNode);
                    }
                    if (!loopVariableWasDefined && !kept)
                        m_definedRegisters.erase(loopVariableReg);
                } else {
                    uint32_t bodyIdx = InvalidBlockId;
                    for (auto succ : block.successors) {
                        if (succ != block.loopLatch.value_or(InvalidBlockId)) {
                            bodyIdx = succ;
                            break;
                        }
                    }
                    if (pastExit)
                        exitIdx = *pastExit;
                    else if (loopExit)
                        exitIdx = *loopExit;
                    else if (block.loopLatch.has_value()) {
                        const uint32_t resolved = ResolveLoopExitFromLatch(m_currentFunction->basicBlocks, *block.loopLatch, block.dwBlockId);
                        if (resolved != InvalidBlockId)
                            exitIdx = resolved;
                    }

                    auto forNode = Fission::MakeShared<ForGeneralNode>();
                    // a well-formed generic-for has a FORGPREP* header tail (>=1 operand: the base register)
                    // and a FORGLOOP latch tail (>=3 operands: base, count, numVars). A malformed CFG can
                    // pair this header with a latch whose tail is neither; reading those operands would be
                    // out of bounds, so drop the sample.
                    const LiftedInstruction *latchTail = (block.loopLatch.has_value() && *block.loopLatch < m_currentFunction->basicBlocks.size())
                                                             ? m_currentFunction->basicBlocks[*block.loopLatch].lpTail
                                                             : nullptr;
                    if (!block.lpTail || block.lpTail->operands.empty() || !latchTail || latchTail->operands.size() < 3)
                        throw Fission::DecompilerError("malformed bytecode: generic-for without a well-formed FORGPREP/FORGLOOP pair");
                    int baseReg = block.lpTail->operands[0].value.reg;
                    int numVars = latchTail->operands[2].value.imm.n & 0xFF;
                    boost::unordered_flat_set<int32_t> definedLoopVariables;
                    for (int i = 0; i < numVars; ++i)
                        if (m_definedRegisters.contains(baseReg + 3 + i))
                            definedLoopVariables.insert(baseReg + 3 + i);
                    // FORGLOOP re-reads generator, state and control each step; a body writing them has no `for` spelling
                    boost::unordered_flat_set<uint32_t> controlLoopBlocks;
                    std::array<bool, 3> controlWritten{};
                    if (block.lpTail->operation == LiftedOperation::FORGPREP && !earlyForExit && *block.loopLatch < m_currentFunction->basicBlocks.size()) {
                        controlLoopBlocks = NaturalLoopBlocks(m_currentFunction->basicBlocks, block.dwBlockId, *block.loopLatch);
                        controlWritten = LoopControlWrites(m_currentFunction->basicBlocks, controlLoopBlocks, block.dwBlockId, *block.loopLatch, baseReg);
                    }
                    bool lowerToWhile = std::ranges::any_of(controlWritten, std::identity{});
                    const bool controlWasDefined[3] = {
                        m_definedRegisters.contains(baseReg), m_definedRegisters.contains(baseReg + 1), m_definedRegisters.contains(baseReg + 2)
                    };

                    {
                        LiftedOperand op;
                        op.type = LiftedOperandType::Register;

                        int32_t genVer = -1, stateVer = -1, indexVer = -1;
                        if (m_currentFunction->implicitUses.contains(block.lpTail)) {
                            const auto &impl = m_currentFunction->implicitUses.at(block.lpTail);
                            if (impl.size() >= 3) {
                                genVer = impl[0];
                                stateVer = impl[1];
                                indexVer = impl[2];
                            }
                        }

                        const bool hasBreakTarget = exitIdx != InvalidBlockId && exitIdx != latchIdx;
                        m_loopExitStack.push_back(hasBreakTarget ? exitIdx : InvalidBlockId);
                        if (earlyForExit) {
                            m_earlyForExits.emplace_back(exitIdx, earlyForExit->second);
                            m_earlyForExits.emplace_back(earlyForExit->first, std::string{});
                        }
                        const auto definedBeforeLoopBody = m_definedRegisters;
                        // the loop variables are bound by the `for`; a write in the body assigns them
                        for (int i = 0; i < numVars; ++i) {
                            m_definedRegisters.insert(baseReg + 3 + i);
                            if (const auto name = LoopDebugName(baseReg + 3 + i, block.lpTail->instructionIndex))
                                if (const auto defs = m_defsByInstruction.find(latchTail); defs != m_defsByInstruction.end())
                                    for (const auto &ref : defs->second)
                                        if (ref.regIndex == baseReg + 3 + i) {
                                            // the debug-local pass already chose this local's (shadow-suffixed) name for every value it writes
                                            const auto chosen = m_currentFunction->variableNames.find(ref);
                                            const std::string loopName = chosen != m_currentFunction->variableNames.end() ? chosen->second : *name;
                                            m_currentFunction->SetVariableName(ref.regIndex, ref.version, loopName);
                                            // the body reads the loop header's merge of this value
                                            if (const auto merges = Phis().byInput.find(ref); merges != Phis().byInput.end())
                                                for (const auto *phi : merges->second)
                                                    m_currentFunction->SetVariableName(phi->operands[0].value.reg, phi->operands[0].ssaVersion, loopName);
                                        }
                        }
                        if (lowerToWhile) {
                            NameLoopControlVersions(controlLoopBlocks, baseReg, {"generator", "state", "control"});
                            for (int r = baseReg; r <= baseReg + 2; ++r)
                                m_definedRegisters.insert(r);
                        }
                        m_openLoops.push_back(opens);
                        forNode->body = CreateBlock(co_await LiftControlFlow(bodyIdx, *block.loopLatch, visited));
                        m_openLoops.pop_back();
                        m_definedRegisters = definedBeforeLoopBody;
                        m_loopExitStack.pop_back();
                        if (earlyForExit)
                            m_earlyForExits.resize(m_earlyForExits.size() - 2);

                        for (int i = 0; i < numVars; ++i) {
                            LiftedOperand varOp;
                            varOp.type = LiftedOperandType::Register;
                            varOp.value.reg = baseReg + 3 + i;
                            if (const auto defs = m_defsByInstruction.find(latchTail); defs != m_defsByInstruction.end())
                                for (const auto &ref : defs->second)
                                    if (ref.regIndex == varOp.value.reg) {
                                        varOp.ssaVersion = ref.version;
                                        break;
                                    }
                            // a loop variable is a fresh per-iteration binding; always its own name, never
                            // LiftExpression (which inlines a reused register's value -> `for <expr> in ...`,
                            // a syntax error). Mirrors the numeric-for loop-variable handling above.
                            forNode->loopVariables.push_back(
                                Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(ResolveVariableName(varOp)))
                            );
                            if (KeepLoopVariable(
                                    m_currentFunction->loopTable.loops[opens], static_cast<uint8_t>(varOp.value.reg), forNode->loopVariables.back(),
                                    forNode->body->body, nodes
                                ))
                                definedLoopVariables.insert(varOp.value.reg);
                        }

                        // Check if all 3 implicit uses come from the same CALL (e.g. pairs(t))
                        LiftedOperand genCheck{op};
                        genCheck.value.reg = baseReg;
                        genCheck.ssaVersion = genVer;
                        LiftedOperand stateCheck{op};
                        stateCheck.value.reg = baseReg + 1;
                        stateCheck.ssaVersion = stateVer;
                        LiftedOperand indexCheck{op};
                        indexCheck.value.reg = baseReg + 2;
                        indexCheck.ssaVersion = indexVer;

                        auto *genDef = genVer >= 0 ? m_currentFunction->GetDefinition(genCheck) : nullptr;
                        auto *stateDef = stateVer >= 0 ? m_currentFunction->GetDefinition(stateCheck) : nullptr;
                        auto *indexDef = indexVer >= 0 ? m_currentFunction->GetDefinition(indexCheck) : nullptr;
                        const auto isNilLoad = [](const LiftedInstruction *definition) {
                            return definition && definition->operation == LiftedOperation::LOAD && definition->operands.size() > 1 &&
                                   definition->operands[1].type == LiftedOperandType::ImmediateNil;
                        };

                        bool allFromSameCall =
                            (genDef && stateDef && indexDef && genDef == stateDef && stateDef == indexDef &&
                             (genDef->operation == LiftedOperation::CALL || genDef->operation == LiftedOperation::CALLFB ||
                              genDef->operation == LiftedOperation::NAMECALL));

                        if (allFromSameCall) {
                            // e.g. for k,v in pairs(t) do; the call returns 3 values
                            forNode->generator = LiftCall(*genDef, genDef->instructionIndex, true);
                            // the ipairs bit stops a safe environment's table walk at the array part; the compiler sets it only after FORGPREP_INEXT
                            if (block.lpTail->operation == LiftedOperation::FORGPREP_NEXT && (static_cast<uint32_t>(latchTail->operands[2].value.imm.n) & 0x80000000u))
                                throw Fission::DecompilerError("malformed bytecode: FORGLOOP ipairs bit on a FORGPREP_NEXT loop");
                            forNode->state = nullptr;
                            forNode->index = nullptr;
                        } else {
                            op.value.reg = baseReg;
                            op.ssaVersion = genVer;
                            forNode->generator = LiftExpression(op, false);
                            const auto *generatorDef = m_currentFunction->GetDefinition(op);
                            const bool globalGenerator =
                                generatorDef && (generatorDef->operation == LiftedOperation::GETIMPORT || generatorDef->operation == LiftedOperation::GETGLOBAL);

                            // The prep's nil state/control loads were consumed above (skipped, not declared),
                            // so do not let LiftExpression resolve them as a recycled register's name.
                            op.value.reg = baseReg + 1;
                            op.ssaVersion = stateVer;
                            forNode->state = isNilLoad(stateDef) ? Fission::MakeShared<NilLiteralNode>() : LiftExpression(op, false);

                            op.value.reg = baseReg + 2;
                            op.ssaVersion = indexVer;
                            forNode->index = isNilLoad(indexDef) ? Fission::MakeShared<NilLiteralNode>() : LiftExpression(op, false);

                            // `for k,v in t do` lowers to [t, nil, nil] (Luau pads to 3). the nil state/control
                            // aren't idiomatic/portable, so collapse to the single-generator form.
                            if (AsLiteral<NilLiteralNode>(forNode->state) && AsLiteral<NilLiteralNode>(forNode->index)) {
                                forNode->state = nullptr;
                                forNode->index = nullptr;
                                KeepSingle(genCheck, forNode->generator);
                            }
                            // a padded nil control compiles the same as an omitted one, except that `next, t` selects FORGPREP_NEXT
                            else if (
                                forNode->state && AsLiteral<NilLiteralNode>(forNode->index) &&
                                (!globalGenerator || block.lpTail->operation == LiftedOperation::FORGPREP_NEXT)
                            ) {
                                forNode->index = nullptr;
                                KeepSingle(stateCheck, forNode->state);
                            }
                        }
                    }
                    nodes.insert(nodes.end(), stmts.begin(), stmts.end());
                    if (lowerToWhile && forNode->state && !forNode->loopVariables.empty()) {
                        auto name = [](const std::string &text) { return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(text)); };
                        auto scope = Fission::MakeShared<BlockStatementNode>();
                        scope->bEmitAsDoBlock = true;
                        scope->body.push_back(Fission::MakeShared<VariableDeclarationNode>(name("generator"), forNode->generator));
                        scope->body.push_back(Fission::MakeShared<VariableDeclarationNode>(name("state"), forNode->state));
                        scope->body.push_back(
                            Fission::MakeShared<VariableDeclarationNode>(name("control"), forNode->index ? forNode->index : Fission::MakeShared<NilLiteralNode>())
                        );
                        std::vector<std::shared_ptr<Expression>> variables;
                        for (const auto &variable : forNode->loopVariables)
                            variables.push_back(name(std::static_pointer_cast<IdentifierExpressionNode>(variable)->identifier->name));
                        const std::string first = std::static_pointer_cast<IdentifierExpressionNode>(forNode->loopVariables.front())->identifier->name;
                        auto step = Fission::MakeShared<CallExpressionNode>(
                            name("generator"), std::vector<std::shared_ptr<Expression>>{name("state"), name("control")}, variables, false, false
                        );
                        step->bIsLocalDeclaration = true;
                        auto done = Fission::MakeShared<IfStatementNode>();
                        done->condition = Fission::MakeShared<BinaryExpressionNode>("==", name(first), Fission::MakeShared<NilLiteralNode>());
                        done->thenBranch = Fission::MakeShared<BlockStatementNode>();
                        done->thenBranch->body.push_back(Fission::MakeShared<BreakStatementNode>());
                        auto whileNode = Fission::MakeShared<WhileStatementNode>();
                        whileNode->condition = Fission::MakeShared<BooleanLiteralNode>(true);
                        whileNode->body = Fission::MakeShared<BlockStatementNode>();
                        whileNode->body->body.push_back(Fission::MakeShared<ExpressionStatementNode>(step));
                        whileNode->body->body.push_back(done);
                        whileNode->body->body.push_back(Fission::MakeShared<AssignmentStatementNode>(name("control"), name(first)));
                        if (forNode->body)
                            whileNode->body->body.insert(whileNode->body->body.end(), forNode->body->body.begin(), forNode->body->body.end());
                        scope->body.push_back(whileNode);
                        nodes.push_back(scope);
                    } else
                        nodes.push_back(forNode);
                    for (int r = 0; lowerToWhile && r < 3; ++r)
                        if (!controlWasDefined[r])
                            m_definedRegisters.erase(baseReg + r);
                    for (int i = 0; i < numVars; ++i)
                        if (!definedLoopVariables.contains(baseReg + 3 + i))
                            m_definedRegisters.erase(baseReg + 3 + i);
                }

                closeLoop(loopNodesStart, opens);
                if (earlyForExit) {
                    auto normalVisited = visited;
                    auto normal = co_await LiftControlFlow(earlyForExit->first, exitIdx, normalVisited);
                    if (!normal.empty()) {
                        auto guard = Fission::MakeShared<IfStatementNode>();
                        guard->condition = Fission::MakeShared<UnaryExpressionNode>(
                            "not ", Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(earlyForExit->second))
                        );
                        guard->thenBranch = CreateBlock(normal);
                        nodes.push_back(guard);
                    }
                }

                nextBlockId = exitIdx == latchIdx ? InvalidBlockId : exitIdx;
            }
            break;
        }
        case BlockType::Return:
            nodes.insert(nodes.end(), stmts.begin(), stmts.end());
            break;
        default: {
            nodes.insert(nodes.end(), stmts.begin(), stmts.end());
            if (!block.successors.empty())
                nextBlockId = block.successors[0];
            break;
        }
        }

        if (nextBlockId == InvalidBlockId)
            break;
        atEntryBlock = entering = false; // past the entry: any further visited block is a real convergence.
        currentBlockId = nextBlockId;
    }

    co_return nodes;
}

std::shared_ptr<BlockStatementNode> ASTLifter::LatchCopy(uint32_t latchId) {
    auto copy = Fission::MakeShared<BlockStatementNode>();
    m_latchCopyNodes.insert(copy.get());
    auto &copies = m_latchCopies[static_cast<int32_t>(latchId)];
    if (copies.lifted)
        for (const auto &statement : *copies.lifted)
            copy->body.push_back(CloneStatement(statement));
    else
        copies.pending.push_back(copy);
    return copy;
}

// a `break` or `continue` of the loop around the statements
static bool HoldsLoopJump(const std::vector<std::shared_ptr<Statement>> &statements) {
    return std::ranges::any_of(statements, [](const std::shared_ptr<Statement> &statement) {
        if (!statement || IsLoopStatement(statement))
            return false;
        bool jumps = statement->nodeKind == ASTNodeKind::BreakStatement || statement->nodeKind == ASTNodeKind::ContinueStatement;
        if (!jumps)
            ForEachChildBlock(statement, [&](const std::vector<std::shared_ptr<Statement>> &nested) { jumps = jumps || HoldsLoopJump(nested); });
        return jumps;
    });
}

std::optional<std::pair<std::vector<std::shared_ptr<Statement>>, bool>> ASTLifter::CloneLiftedWalk(uint32_t fromBlockId, uint32_t stopBlockId) const {
    const auto found = m_blockLifts.find(fromBlockId);
    if (found == m_blockLifts.end())
        return std::nullopt;
    const uint32_t exitBlockId = m_loopExitStack.empty() ? InvalidBlockId : m_loopExitStack.back();
    std::vector<std::shared_ptr<Statement>> statements;
    boost::unordered_flat_set<uint32_t> followed{fromBlockId};
    const uint32_t openLoop = m_openLoops.empty() ? Fission::LoopTable::kNone : m_openLoops.back();
    for (const BlockLift *lift = found->second.get();;) {
        if ((lift->exit != exitBlockId || lift->loop != openLoop) && (HoldsLoopJump(lift->statements) || HoldsLoopJump(lift->trailer)))
            return std::nullopt;
        for (const auto &statement : lift->statements)
            statements.push_back(CloneStatement(statement));
        if (lift->next == exitBlockId && exitBlockId != InvalidBlockId)
            return std::pair{std::move(statements), true};
        if (lift->successor) {
            if (lift->successor->block == stopBlockId)
                return std::pair{std::move(statements), false};
            lift = lift->successor.get();
            continue;
        }
        // the trailer is what that walk emitted on reaching `next`; this one ends there
        if (lift->next == stopBlockId && stopBlockId != InvalidBlockId)
            return std::pair{std::move(statements), false};
        if (lift->next != stopBlockId && lift->next != InvalidBlockId && lift->trailer.empty())
            return std::nullopt;
        // a trailer copied from `next`'s own walk ran to that walk's stop, which can lie past this one's: follow that walk instead
        const auto leaves = [](const std::shared_ptr<Statement> &last) {
            return last->nodeKind == ASTNodeKind::BreakStatement || last->nodeKind == ASTNodeKind::ContinueStatement ||
                   last->nodeKind == ASTNodeKind::ReturnExpression;
        };
        if (!lift->trailer.empty() && !leaves(lift->trailer.back())) {
            const auto resumed = m_blockLifts.find(lift->next);
            if (resumed != m_blockLifts.end() && followed.insert(lift->next).second) {
                lift = resumed->second.get();
                continue;
            }
            if (lift->stop != stopBlockId)
                return std::nullopt;
        }
        for (const auto &statement : lift->trailer)
            statements.push_back(CloneStatement(statement));
        return std::pair{std::move(statements), false};
    }
}

void ASTLifter::SpliceLatchCopies(std::vector<std::shared_ptr<Statement>> &statements) {
    // a latch read only as a loop condition never lifts its statements on the walk
    std::vector<int32_t> unlifted;
    for (const auto &[latchId, copies] : m_latchCopies)
        if (!copies.pending.empty())
            unlifted.push_back(latchId);
    for (const int32_t latchId : unlifted)
        LiftBlockInstructions(m_currentFunction->basicBlocks[latchId]);
    const auto splice = [&](this auto &self, std::vector<std::shared_ptr<Statement>> &body) -> void {
        std::vector<std::shared_ptr<Statement>> flattened;
        flattened.reserve(body.size());
        for (auto &statement : body) {
            ForEachChildBlock(statement, self);
            if (const auto block = NodeCast<BlockStatementNode>(statement); block && m_latchCopyNodes.contains(block.get())) {
                self(block->body);
                flattened.insert(flattened.end(), block->body.begin(), block->body.end());
            } else {
                flattened.push_back(std::move(statement));
            }
        }
        body = std::move(flattened);
    };
    if (!m_latchCopyNodes.empty())
        splice(statements);
}

// `function name() ... end` stores the closure as it is made; one stored later is a value until then.
void ASTLifter::NameGlobalFunction(const LiftedInstruction &closure, FunctionDeclarationNode &function) {
    const auto &made = closure.operands[0];
    const auto users = m_currentFunction->users.find({static_cast<uint8_t>(made.value.reg), made.ssaVersion});
    if (users == m_currentFunction->users.end() || users->second.empty())
        return;
    const auto *store = users->second.front();
    if (store->operation != LiftedOperation::SETGLOBAL || store->operands.size() < 2 || store->instructionIndex <= closure.instructionIndex ||
        BlockOf(store) != BlockOf(&closure) || !std::ranges::all_of(users->second, [&](const auto *other) { return other == store; }) ||
        !std::all_of(&closure + 1, store, [](const LiftedInstruction &between) {
            return between.operation == LiftedOperation::NOP || between.operation == LiftedOperation::CAPTURE || between.operation == LiftedOperation::LOAD ||
                   between.operation == LiftedOperation::MOVE;
        }))
        return;
    const auto &name = ConstantAt(store->operands[1].value.imm.k);
    if (name.kType != LUA_TSTRING)
        return;
    function.bIsLocalDeclaration = false;
    function.functionName = std::get<std::string>(name.constantData);
    m_emission.MarkEmitted(store->instructionIndex);
}

std::vector<std::shared_ptr<Statement>> ASTLifter::LiftBlockInstructions(const BasicBlock &block, bool forceDefinitions) {
    if (block.lpHead && !m_renderedBlocks.insert(block.dwBlockId).second)
        for (const auto *instruction = block.lpHead; instruction <= block.lpTail; ++instruction)
            if (m_emission.Spent(instruction->instructionIndex) && StaysAsStatement(instruction)) {
                // the paths met there or at a block all of them pass on the way
                std::vector<uint32_t> shared;
                EnsureDominatorIntervals();
                for (auto at = static_cast<int32_t>(block.dwBlockId); at > 0;) {
                    const auto &preds = m_currentFunction->basicBlocks[at].predecessors;
                    if (std::ranges::count_if(preds, [&](uint32_t pred) { return !BlockDominates(at, static_cast<int32_t>(pred)); }) > 1)
                        shared.push_back(static_cast<uint32_t>(at));
                    const auto above = m_dominators->find(at);
                    at = above == m_dominators->end() || above->second.idom == at ? -1 : above->second.idom;
                }
                throw SharedBlockError(std::move(shared), std::format("B{} runs on two paths but was only written out on one", block.dwBlockId));
            }
    auto statements = EmitBlockInstructions(block, forceDefinitions);
    const auto &table = m_currentFunction->loopTable;
    const uint32_t loop = table.LoopOf(block.dwBlockId);
    if (!block.lpHead || loop == Fission::LoopTable::kNone || (block.dwBlockId != table.loops[loop].latch && block.dwBlockId != table.loops[loop].continueAt))
        return statements;
    auto &copies = m_latchCopies[BlockOf(block.lpHead)];
    if (copies.lifted)
        return statements;
    copies.lifted = statements;
    for (const auto &copy : copies.pending)
        for (const auto &statement : statements)
            copy->body.push_back(CloneStatement(statement));
    copies.pending.clear();
    return statements;
}

std::vector<std::shared_ptr<Expression>> ASTLifter::FoldMultiAssignment(
    const LiftedInstruction &def, const std::shared_ptr<Expression> &call, const std::vector<SSARef> &defs, std::vector<std::shared_ptr<Statement>> &statements,
    bool &declares
) {
    declares = false;
    if (defs.size() < 2)
        return {};
    const int32_t index = def.instructionIndex;
    const auto isTemp = [&](const LiftedOperand &operand) {
        return operand.type == LiftedOperandType::Register &&
               std::ranges::any_of(defs, [&](const SSARef &ref) { return ref.regIndex == operand.value.reg && ref.version == operand.ssaVersion; });
    };
    std::vector<const LiftedInstruction *> assigns;
    int32_t windowEnd = index;
    for (const auto &ref : defs) {
        const auto users = m_currentFunction->users.find(ref);
        const auto *assign = users != m_currentFunction->users.end() && users->second.size() == 1 ? users->second.front() : nullptr;
        if (!assign || assign->instructionIndex <= index || assign->operands.size() < 2)
            return {};
        const bool local = assign->operation == LiftedOperation::MOVE && assign->operands[0].value.reg < ref.regIndex &&
                           std::ranges::none_of(
                               assigns,
                               [&](const LiftedInstruction *other) {
                                   return other->operation == LiftedOperation::MOVE && other->operands[0].value.reg == assign->operands[0].value.reg;
                               }
                           );
        const bool store = (assign->operation == LiftedOperation::SETTABLE || assign->operation == LiftedOperation::SETTABLEKS ||
                            assign->operation == LiftedOperation::SETTABLEN || assign->operation == LiftedOperation::SETGLOBAL ||
                            assign->operation == LiftedOperation::SETUPVAL) &&
                           isTemp(assign->operands[0]) && std::ranges::none_of(assign->operands | std::views::drop(1), isTemp);
        if (!local && !store)
            return {};
        assigns.push_back(assign);
        windowEnd = std::max(windowEnd, assign->instructionIndex);
    }
    const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
    if (windowEnd - index > 2 * static_cast<int32_t>(defs.size()) || BlockOf(&instructions[windowEnd]) != BlockOf(&def) ||
        !std::ranges::all_of(std::views::iota(index + 1, windowEnd + 1), [&](int32_t k) {
            return instructions[k].operation == LiftedOperation::NOP || std::ranges::find(assigns, &instructions[k]) != assigns.end();
        }))
        return {};

    const auto overTemporary = [&](const SSARef &target, const LiftedInstruction *move) {
        return UnreadValue(target) && TakenFromTop(ReachingDefinition(target, BlockOf(move)), target);
    };
    // `local a, b = f()` takes the results where the call leaves them: copied down, they go to variables that are there
    const auto stands = [&](const LiftedInstruction *move) {
        const SSARef target{static_cast<uint8_t>(move->operands[0].value.reg), move->operands[0].ssaVersion};
        return !m_registersShuffled && m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty() && !MayBeInlined(&def) &&
               m_definedRegisters.contains(target.regIndex) && OlderLocalEncloses(target, BlockOf(move)) && !overTemporary(target, move);
    };
    const bool standing =
        std::ranges::all_of(assigns, [&](const LiftedInstruction *assign) { return assign->operation == LiftedOperation::MOVE && stands(assign); });
    const auto declared = [&](const LiftedInstruction *move) {
        return standing || (ClassifyRegisterWrite(*move).defined && !DeclaresLocal(*move, move->operands[0]));
    };
    // one statement declares or assigns: where the debug info opens a local, the unnamed results beside it are declared with it
    const bool opens = std::ranges::any_of(assigns, [&](const LiftedInstruction *assign) {
        return assign->operation == LiftedOperation::MOVE && BeginsDebugLocal(*assign, assign->operands[0].value.reg) &&
               DeclaresLocal(*assign, assign->operands[0]);
    });
    declares = std::ranges::all_of(assigns, [&](const LiftedInstruction *assign) {
        return assign->operation == LiftedOperation::MOVE &&
               (!declared(assign) ||
                (opens && m_currentFunction->UseCount(SSARef{static_cast<uint8_t>(assign->operands[0].value.reg), assign->operands[0].ssaVersion}) == 0));
    });
    std::vector<std::shared_ptr<Expression>> targets;
    for (const auto *assign : assigns) {
        m_emission.MarkEmitted(assign->instructionIndex);
        targets.push_back(assign->operation == LiftedOperation::MOVE ? nullptr : LiftStoreTarget(*assign));
    }
    // the call and the places stored to are read ahead of any store
    const auto readsFirst = [&](const std::string &name) {
        return (call && DeclarationHoister::ExpressionMentions(call, name)) || std::ranges::any_of(targets, [&](const auto &target) {
                   return target && !NodeCast<IdentifierExpressionNode>(target) && DeclarationHoister::ExpressionMentions(target, name);
               });
    };
    for (size_t at = 0; at < assigns.size(); ++at) {
        const auto *assign = assigns[at];
        if (targets[at])
            continue;
        // beside a target declared before, a local still around it takes the value: the call may read what that one held
        const SSARef target{assign->operands[0].value.reg, assign->operands[0].ssaVersion};
        auto name = Fission::MakeShared<Identifier>(ResolveVariableName(assign->operands[0], false));
        const bool bare = !declares && !declared(assign) && !readsFirst(name->name) &&
                          (!m_definedRegisters.contains(target.regIndex) || !OlderLocalEncloses(target, BlockOf(assign)) || overTemporary(target, assign));
        if (bare)
            statements.push_back(Fission::MakeShared<VariableDeclarationNode>(name));
        m_definedRegisters.insert(target.regIndex);
        targets[at] = Fission::MakeShared<IdentifierExpressionNode>(name);
    }
    return targets;
}

std::vector<std::shared_ptr<Statement>> ASTLifter::EmitBlockInstructions(const BasicBlock &block, bool forceDefinitions) {
    std::vector<std::shared_ptr<Statement>> statements;
    if (!block.lpHead)
        return statements;

    const auto activeLocalName = [&](const LiftedInstruction &instruction, const LiftedOperand &target) -> std::optional<std::string> {
        for (const auto &local : m_currentFunction->lpLiftedFunction->lpDeserialized->locvars)
            if (local.reg == target.value.reg && local.startpc <= instruction.instructionIndex && instruction.instructionIndex < local.endpc &&
                !local.varname.empty()) {
                const auto chosen = m_currentFunction->debugLocalNames.find({local.reg, local.startpc});
                return chosen != m_currentFunction->debugLocalNames.end() ? chosen->second : m_currentFunction->DebugLocalName(local.varname);
            }
        return std::nullopt;
    };

    // whether a closure is written over a value of the variable that holds its register, read past it or not
    const auto writesOpenVariable = [&](const LiftedInstruction &closure) {
        const auto reg = closure.operands[0].value.reg;
        return m_definedRegisters.contains(reg) && !m_registersShuffled && MergeSpansWrite(static_cast<uint8_t>(reg), BlockOf(&closure));
    };

    // a closure holding a copy of itself is in a variable nothing else writes
    const auto holdsItself = [&](const LiftedInstruction &closure) {
        const auto &instructions = m_currentFunction->lpLiftedFunction->instructions;
        for (size_t at = static_cast<size_t>(closure.instructionIndex) + 1; at < instructions.size() && instructions[at].operation == LiftedOperation::CAPTURE;
             ++at)
            if (const auto &capture = instructions[at].operands;
                capture.size() > 1 && capture[0].value.imm.n == 0 && capture[1].type == LiftedOperandType::Register &&
                capture[1].value.reg == closure.operands[0].value.reg && capture[1].ssaVersion == closure.operands[0].ssaVersion)
                return true;
        return false;
    };

    // whether a closure is declared where it is made instead of assigned to a variable already open
    const auto opensVariable = [&](const LiftedInstruction &closure) {
        if (!m_registersShuffled && holdsItself(closure))
            return true;
        const auto &made = closure.operands[0];
        if (!m_definedRegisters.contains(made.value.reg) || DeclaresLocal(closure, made))
            return true;
        return !activeLocalName(closure, made) && !IsParameterRegister(made.value.reg) &&
               !m_capturedVariableWrites.contains({made.value.reg, made.ssaVersion}) && !ClassifyRegisterWrite(closure).fills && !writesOpenVariable(closure) &&
               !ReadAfterEnclosingLoop(*m_currentFunction, closure, made);
    };

    // an inlined call copies the closures its callee creates into the caller; a copy nothing reads would lift its whole child tree again
    const auto isUnobservedInlineCopy = [&](const LiftedInstruction &closure, const DeserializedFunction *proto) {
        const auto &output = closure.operands[0];
        const SSARef ref{static_cast<uint8_t>(output.value.reg), output.ssaVersion};
        if (m_currentFunction->UseCount(ref) != 0 || m_currentFunction->IsConsumedByPhi(output) || m_referenceCapturedValues.contains(ref) ||
            m_capturedVariableWrites.contains(ref))
            return false;
        const auto *function = m_currentFunction->lpLiftedFunction->lpDeserialized;
        if (m_nestedProtosOf != function) {
            m_nestedProtosOf = function;
            m_nestedProtos.clear();
            std::vector<const DeserializedFunction *> below;
            for (const auto *child : function->subfunctions)
                if (child)
                    below.push_back(child);
            while (!below.empty()) {
                const auto *at = below.back();
                below.pop_back();
                for (const auto *child : at->subfunctions)
                    if (child && m_nestedProtos.insert(child).second)
                        below.push_back(child);
            }
        }
        if (proto && !m_nestedProtos.contains(proto))
            return false;
        boost::unordered_flat_set<const DeserializedFunction *> seen;
        std::vector<const DeserializedFunction *> pending;
        for (const auto *child : function->subfunctions)
            if (child && child != proto && seen.insert(child).second)
                pending.push_back(child);
        while (!pending.empty()) {
            const auto *at = pending.back();
            pending.pop_back();
            for (const auto *child : at->subfunctions) {
                if (child == proto)
                    return true;
                if (child && seen.insert(child).second)
                    pending.push_back(child);
            }
        }
        return false;
    };

    const auto freshListName = [&](const LiftedInstruction &setList) {
        std::string name = std::format("__fission_list_{}", setList.instructionIndex);
        const auto occupied = [&](const std::string &candidate) {
            if (m_currentFunction->enclosingNames.contains(candidate))
                return true;
            for (const auto &[_, value] : m_currentFunction->variableNames)
                if (value == candidate)
                    return true;
            if (m_currentFunction->ssaOverrides.Holds(candidate))
                return true;
            for (const auto &[_, value] : m_currentFunction->globalRegNames)
                if (value == candidate)
                    return true;
            for (const auto &[_, value] : m_currentFunction->upvalueNames)
                if (value == candidate)
                    return true;
            for (const auto &local : m_currentFunction->lpLiftedFunction->lpDeserialized->locvars)
                if (local.varname == candidate)
                    return true;
            for (const auto &constant : m_currentFunction->lpLiftedFunction->lpDeserialized->constants)
                if (constant.kType == LUA_TSTRING && std::get<std::string>(constant.constantData) == candidate)
                    return true;
            return false;
        };
        for (int suffix = 2; occupied(name); ++suffix)
            name = std::format("__fission_list_{}_{}", setList.instructionIndex, suffix);
        return name;
    };

    for (int i = block.lpHead->instructionIndex; i <= block.lpTail->instructionIndex; ++i) {
        if (m_emission.Emitted(i))
            continue;

        const OriginStamp stamp{statements, statements.size(), i};
        const auto &inst = m_currentFunction->lpLiftedFunction->instructions[i];

        // `for x in expr` lowers to [expr, nil, nil]; the two nil registers are padding for the prep
        // instruction, not user assignments. Skip their LOADs so they do not surface as `v = nil`
        // statements through a recycled register. The loads may sit in the loop's preheader block, so
        // identify them by the loop-prep consumer rather than by this block's terminator.
        if (inst.operation == LiftedOperation::LOAD && inst.operands.size() > 1 && inst.operands[0].type == LiftedOperandType::Register &&
            inst.operands[1].type == LiftedOperandType::ImmediateNil) {
            const SSARef loadRef{static_cast<uint8_t>(inst.operands[0].value.reg), inst.operands[0].ssaVersion};
            if (const auto users = m_currentFunction->users.find(loadRef); users != m_currentFunction->users.end()) {
                const bool loopPadding = std::ranges::any_of(users->second, [&](const LiftedInstruction *user) {
                    if (!user || user->operands.empty())
                        return false;
                    if (user->operation != LiftedOperation::FORGPREP && user->operation != LiftedOperation::FORGPREP_NEXT &&
                        user->operation != LiftedOperation::FORGPREP_INEXT)
                        return false;
                    const int base = user->operands[0].value.reg;
                    return inst.operands[0].value.reg == base + 1 || inst.operands[0].value.reg == base + 2;
                });
                if (loopPadding) {
                    m_emission.MarkEmitted(i);
                    continue;
                }
            }
        }

        if (m_hasClasses && inst.operation == LiftedOperation::LOAD && inst.operands.size() > 1 && inst.operands[1].type == LiftedOperandType::ImmediateNil) {
            const SSARef ref{static_cast<uint8_t>(inst.operands[0].value.reg), inst.operands[0].ssaVersion};
            if (const auto className = HoistedClassName(*m_currentFunction, ref)) {
                // the later `class` statement binds the name for the whole block
                m_currentFunction->SetVariableName(ref.regIndex, ref.version, *className);
                m_emission.MarkEmitted(i);
                continue;
            }
        }

        if (inst.operation == LiftedOperation::NEWCLASS && inst.operands.size() >= 4) {
            const auto &shapeConst = ConstantAt(inst.operands[3].value.imm.k);
            if (!shapeConst.IsClassShape())
                throw Fission::DecompilerError("malformed NEWCLASS: AUX is not a class-shape constant");
            const auto &shape = std::get<LuauClassShape>(shapeConst.constantData);
            auto classNode =
                Fission::MakeShared<ClassDeclarationNode>(shape.className, shape.propertyNames, std::vector<std::shared_ptr<FunctionDeclarationNode>>{});
            classNode->privatePropertyNames = shape.privatePropertyNames;
            classNode->bOpen = inst.operands[2].type == LiftedOperandType::ImmediateBool && inst.operands[2].value.imm.b;
            if (inst.operands[1].type == LiftedOperandType::Register)
                classNode->superclass = LiftExpression(inst.operands[1]);

            const SSARef classRef{static_cast<uint8_t>(inst.operands[0].value.reg), inst.operands[0].ssaVersion};
            m_pendingClasses[classRef] = classNode;
            classNode->bLocal = ClassIsLocal(classRef);
            BindClassName(*classNode, classRef);
            statements.push_back(classNode);
            m_emission.MarkEmitted(i);
            continue;
        }

        // V10 class declaration: a LOAD of a class-shape constant is the class value. Park an initially
        // method-less `class Name ... end` (name + property names from the shape); each NEWCLASSMEMBER on
        // this register then appends its method (see the NEWCLASSMEMBER case). Bind the class register to
        // its name so later reads (e.g. `return Name`) resolve to it.
        if (inst.operation == LiftedOperation::LOAD && inst.operands.size() >= 2 && inst.operands[1].type == LiftedOperandType::ImmediateConstant) {
            const auto &shapeConst = ConstantAt(inst.operands[1].value.imm.k);
            if (shapeConst.IsClassShape()) {
                const auto &shape = std::get<LuauClassShape>(shapeConst.constantData);
                const SSARef classRef{static_cast<uint8_t>(inst.operands[0].value.reg), inst.operands[0].ssaVersion};

                auto classNode =
                    Fission::MakeShared<ClassDeclarationNode>(shape.className, shape.propertyNames, std::vector<std::shared_ptr<FunctionDeclarationNode>>{});
                classNode->privatePropertyNames = shape.privatePropertyNames;
                m_pendingClasses[classRef] = classNode;
                classNode->bLocal = ClassIsLocal(classRef);
                BindClassName(*classNode, classRef);

                statements.push_back(classNode);
                m_emission.MarkEmitted(i);
                continue;
            }
        }

        if (m_deferToConditionInline.contains(&inst) && inst.operation != LiftedOperation::NEWCLOSURE && inst.operation != LiftedOperation::DUPCLOSURE)
            continue;

        // Normally an inlinable def is skipped (materialized at its use). Under forceDefinitions it is
        // emitted so header defs survive; except a def deferred to its terminator condition, which the
        // condition inlines once (see the repeat-until Pattern 2 lift); force-emitting it too would run
        // an effectful `repeat until f()` twice.
        const bool openCall = (inst.operation == LiftedOperation::CALL || inst.operation == LiftedOperation::CALLFB) && inst.operands.size() > 2 &&
                              inst.operands[2].value.imm.n == 0;
        // forcing exists for values leaving the header; one consumed by a statement of the header renders there
        const auto consumedInHeader = [&] {
            const auto defs = m_defsByInstruction.find(&inst);
            if (defs == m_defsByInstruction.end() || defs->second.empty())
                return false;
            for (const auto &ref : defs->second) {
                const auto users = m_currentFunction->users.find(ref);
                if (users == m_currentFunction->users.end() || users->second.empty())
                    return false;
                for (const auto *user : users->second)
                    if (user == block.lpTail || BlockOf(user) != BlockOf(&inst))
                        return false;
            }
            return true;
        };
        if (ShouldInline(&inst) && (!forceDefinitions || m_deferToConditionInline.contains(&inst) || openCall ||
                                    inst.operation == LiftedOperation::GETVARARGS || m_compoundInlined.contains(&inst) || consumedInHeader()))
            continue;
        if (forceDefinitions && m_emission.FoldConsumed(inst.instructionIndex))
            continue; // already rendered inside a folded table constructor

        if (const auto compound = m_compoundAssignments.find(&inst); compound != m_compoundAssignments.end()) {
            const auto &op = *compound->second.operation;
            auto target = LiftStoreTarget(inst);
            if (op.operation == LiftedOperation::CONCAT) {
                const auto joined = LiftExpression(inst.operands[0]);
                statements.push_back(Fission::MakeShared<CompoundBinaryExpressionNode>("..", target, NodeAs<BinaryExpressionNode>(joined)->right));
                continue;
            }
            auto rhs = HasConstantRightOperand(op.operation) ? ConstantLiteral(op.operands[2].value.imm.k) : LiftExpression(op.operands[2]);
            statements.push_back(Fission::MakeShared<CompoundBinaryExpressionNode>(BinaryOperatorSymbol(op.operation), target, rhs));
            continue;
        }

        switch (inst.operation) {
        case LiftedOperation::GETVARARGS: {
            const auto found = m_defsByInstruction.find(&inst);
            auto defs = found != m_defsByInstruction.end() ? found->second : std::vector<SSARef>{};
            std::ranges::sort(defs, {}, &SSARef::regIndex);
            const int32_t baseReg = inst.operands[0].value.reg;
            // one value into one register is an ordinary definition, recycled-register locals included
            if (inst.operands.size() > 1 && inst.operands[1].value.imm.n == 2 && defs.size() == 1 && defs.front().regIndex == baseReg)
                goto liftDefinition;
            bool declares = false;
            if (auto targets = FoldMultiAssignment(inst, nullptr, defs, statements, declares); !targets.empty()) {
                auto spread = Fission::MakeShared<CallExpressionNode>(
                    Fission::MakeShared<VarArgExpression>(), std::vector<std::shared_ptr<Expression>>{}, targets, false, false
                );
                spread->bSpreadsVarArgs = true;
                spread->bIsLocalDeclaration = declares;
                statements.push_back(Fission::MakeShared<ExpressionStatementNode>(spread));
                m_emission.MarkEmitted(inst.instructionIndex);
                break;
            }
            // results bind by position, so unread leading ones still take a slot; a by-reference
            // captured target updates the closure's upvalue even without an SSA reader.
            int32_t lastUsed = -1;
            for (const auto &ref : defs)
                if (m_currentFunction->UseCount(ref) > 0 || BeginsDebugLocal(inst, ref.regIndex) || m_referenceCapturedValues.contains(ref))
                    lastUsed = ref.regIndex;
            std::erase_if(defs, [&](const SSARef &ref) { return ref.regIndex > lastUsed; });
            const auto defined = std::ranges::count_if(defs, [&](const SSARef &ref) { return m_definedRegisters.contains(ref.regIndex); });
            // A register reused from an earlier lifetime is already in m_definedRegisters, but a debug
            // local that starts at this instruction proves the source declared fresh names here.
            const bool debugDeclares = std::ranges::any_of(defs, [&](const SSARef &ref) { return BeginsDebugLocal(inst, ref.regIndex); });
            // as for a call's results: registers no older local holds here take new locals
            const auto *proto = m_currentFunction->lpLiftedFunction->lpDeserialized;
            const bool fresh =
                defined > 0 && proto->locvars.empty() && BlockOf(&inst) >= 0 && std::ranges::all_of(defs, [&](const SSARef &ref) {
                    return ref.regIndex >= proto->numparams && (!m_definedRegisters.contains(ref.regIndex) || !OlderLocalEncloses(ref, BlockOf(&inst)));
                });
            if (defs.size() > 1 && (defined == 0 || defined == static_cast<std::ptrdiff_t>(defs.size()) || debugDeclares || fresh)) {
                std::vector<std::shared_ptr<Expression>> targets;
                for (const auto &ref : defs) {
                    auto name = Fission::MakeShared<Identifier>(ResolveVariableName({LiftedOperandType::Register, {ref.regIndex}, ref.version}));
                    name->bTemporary = IsTemporary(ref);
                    targets.push_back(Fission::MakeShared<IdentifierExpressionNode>(name));
                }
                auto spread = Fission::MakeShared<CallExpressionNode>(
                    Fission::MakeShared<VarArgExpression>(), std::vector<std::shared_ptr<Expression>>{}, targets, false, false
                );
                spread->bSpreadsVarArgs = true;
                spread->bIsLocalDeclaration = defined == 0 || debugDeclares || fresh;
                statements.push_back(Fission::MakeShared<ExpressionStatementNode>(spread));
                m_emission.MarkEmitted(inst.instructionIndex);
                break;
            }
            for (const auto &ref : defs) {
                LiftedOperand output{};
                output.type = LiftedOperandType::Register;
                output.value.reg = ref.regIndex;
                output.ssaVersion = ref.version;

                const bool isDefined = m_definedRegisters.contains(ref.regIndex);
                auto target = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(ResolveVariableName(output)));
                std::shared_ptr<Expression> value = Fission::MakeShared<VarArgExpression>();
                if (ref.regIndex != baseReg) {
                    auto values = Fission::MakeShared<TableLiteralNode>(std::vector<std::shared_ptr<Expression>>{value});
                    value = Fission::MakeShared<IndexExpressionNode>(values, Fission::MakeShared<NumberLiteralNode>(ref.regIndex - baseReg + 1));
                }

                if (isDefined)
                    statements.push_back(Fission::MakeShared<AssignmentStatementNode>(target, value));
                else
                    statements.push_back(Fission::MakeShared<VariableDeclarationNode>(target, value));
            }
            m_emission.MarkEmitted(inst.instructionIndex);
            break;
        }
        case LiftedOperation::SETGLOBAL:
        case LiftedOperation::SETTABLE:
        case LiftedOperation::SETTABLEKS:
        case LiftedOperation::SETTABLEN:
        case LiftedOperation::SETUPVAL: {
            if (BindsClassGlobal(inst))
                break;
            // a store folding into a constructor that inlines at its reader renders there
            if (StoreTargetsFreshTable(&inst))
                if (const auto *table = m_currentFunction->GetDefinition(inst.operands[1]); table && ShouldInline(table))
                    break;
            auto target = LiftStoreTarget(inst);
            statements.push_back(Fission::MakeShared<AssignmentStatementNode>(target, LiftExpression(inst.operands[0])));
            break;
        }
        case LiftedOperation::NEWCLASSMEMBER: {
            // V10 class-member registration. operand[0] = class register, operand[1] = the value register
            // (the compiled method closure), operand[2] = member-name constant.
            const auto &k = ConstantAt(inst.operands[2].value.imm.k);
            if (k.kType != LUA_TSTRING)
                break; // non-string member name: nothing sensible to emit.
            const auto &memberName = std::get<std::string>(k.constantData);

            // If the class register belongs to a reconstructed `class ... end` (its LOAD carried a class
            // shape), fold this method into the class body as `function name(self, ...) ... end`.
            const SSARef classRef{static_cast<uint8_t>(inst.operands[0].value.reg), inst.operands[0].ssaVersion};
            if (auto pc = m_pendingClasses.find(classRef); pc != m_pendingClasses.end()) {
                if (auto fn = NodeCast<FunctionDeclarationNode>(LiftExpression(inst.operands[1]))) {
                    fn->functionName = memberName;
                    fn->bAnonymousInline = false;
                    fn->bIsLocalDeclaration = false;
                    fn->bPrivateMember = inst.operands.size() > 3 && inst.operands[3].value.imm.b;
                    // the receiver (register 0) already renders as `self` in both the param list and the
                    // body: SetReceiverName was applied before this closure's body was sub-lifted.
                    pc->second->methods.push_back(std::move(fn));
                    // what the method captures can be set between the class and its member
                    if (const auto at = std::ranges::find(statements, std::static_pointer_cast<Statement>(pc->second)); at != statements.end())
                        std::rotate(at, at + 1, statements.end());
                }
                break;
            }

            // Otherwise a bare member registration on a plain table: `class.member = <value>`.
            auto memExpr = Fission::MakeShared<MemberExpressionNode>(LiftExpression(inst.operands[0]), memberName);
            statements.push_back(Fission::MakeShared<AssignmentStatementNode>(memExpr, LiftExpression(inst.operands[1])));
            break;
        }
        case LiftedOperation::SETLIST: {
            // A SETLIST that LiftTableLiteral declined to fold into a `{ ... }` constructor (an element
            // would forward-reference a value declared after the table). Emit each element as its own
            // `t[index] = elem` assignment; by now every contributing local is declared. operands[3] is
            // the aux start index (1-based; SETLIST writes table[aux + k] = R(base + k)).
            // Only a SETLIST on a *local* table reaches here meaningfully: such a table is declared at
            // its NEWTABLE (earlier in this block), so the assignment target exists. A SETLIST on an
            // inlinable table is folded into a `{...}` literal at the table's use site (a later RETURN /
            // call), which the block loop has not reached yet; skip it so we do not also emit bogus
            // `({...})[i] = ...` statements against a throwaway literal.
            if (const auto *tableDef = m_currentFunction->GetDefinition(inst.operands[0]); tableDef && ShouldInline(tableDef))
                break;
            if (!m_currentFunction->implicitUses.contains(&inst))
                break;
            const auto &versions = m_currentFunction->implicitUses.at(&inst);
            const int32_t aux = (inst.operands.size() > 3 && inst.operands[3].value.imm.n >= 1) ? inst.operands[3].value.imm.n : 1;
            // A variadic SETLIST (`B == 0`: up to the top) spreads its final element's call results
            // into consecutive slots. `t[i] = f()` keeps only the first result, silently dropping the
            // rest (nasty1063 lost a -0.5 table entry). Copy the full result run instead:
            //   local __r = table.pack(f()); table.move(__r, 1, __r.n, i, t)
            const bool variadic = inst.operands.size() > 2 && inst.operands[2].value.imm.n == 0;
            const auto globalTable = [&](const std::string &field) {
                return Fission::MakeShared<MemberExpressionNode>(Fission::MakeShared<IdentifierExpressionNode>(GlobalIdentifier("table")), field);
            };
            for (size_t k = 0; k < versions.size(); ++k) {
                if (k == 0) {
                    LiftedOperand first{};
                    first.type = LiftedOperandType::Register;
                    first.value.reg = inst.operands[1].value.reg;
                    first.ssaVersion = versions.front();
                    if (const auto *firstDef = m_currentFunction->GetDefinition(first); firstDef && m_emission.InlineConsumed(firstDef->instructionIndex) &&
                                                                                        m_currentFunction->UseCount({first.value.reg, first.ssaVersion}) < 2)
                        continue;
                }
                auto elem = LiftSetListElement(inst, k, false);
                const bool lastElement = k + 1 == versions.size();
                const bool spreads = variadic && lastElement &&
                                     (NodeCast<CallExpressionNode>(elem) || NodeCast<NameCallExpressionNode>(elem) ||
                                      NodeCast<VarArgExpression>(elem));
                if (spreads) {
                    const std::string packed = freshListName(inst);
                    auto packCall = Fission::MakeShared<CallExpressionNode>(
                        globalTable("pack"), std::vector<std::shared_ptr<Expression>>{elem}, std::vector<std::shared_ptr<Expression>>{}, false, false
                    );
                    packCall->inlineCall = true;
                    auto packing = Fission::MakeShared<VariableDeclarationNode>(
                        Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(packed)), packCall
                    );
                    packing->listTail = aux + static_cast<int32_t>(k);
                    statements.push_back(packing);
                    auto packedRef = [&]() { return Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(packed)); };
                    std::vector<std::shared_ptr<Expression>> moveArgs;
                    moveArgs.push_back(packedRef());
                    moveArgs.push_back(Fission::MakeShared<NumberLiteralNode>(1.0));
                    moveArgs.push_back(Fission::MakeShared<MemberExpressionNode>(packedRef(), "n"));
                    moveArgs.push_back(Fission::MakeShared<NumberLiteralNode>(static_cast<double>(aux + static_cast<int32_t>(k))));
                    moveArgs.push_back(LiftExpression(inst.operands[0]));
                    auto moveCall = Fission::MakeShared<CallExpressionNode>(
                        globalTable("move"), std::move(moveArgs), std::vector<std::shared_ptr<Expression>>{}, false, false
                    );
                    statements.push_back(Fission::MakeShared<ExpressionStatementNode>(moveCall));
                    continue;
                }
                auto idxExpr = Fission::MakeShared<IndexExpressionNode>(
                    LiftExpression(inst.operands[0]), Fission::MakeShared<NumberLiteralNode>(static_cast<double>(aux + static_cast<int32_t>(k)))
                );
                auto assignment = Fission::MakeShared<AssignmentStatementNode>(idxExpr, elem);
                assignment->bListItem = true;
                statements.push_back(assignment);
            }
            break;
        }
        case LiftedOperation::RETURN: {
            std::vector<std::shared_ptr<Expression>> rets;
            // True when the final return value came from the multiret tail-spread path below (a `return
            // f()` that spreads all of f's results). When false, a call as the last value was truncated
            // to a fixed count by the bytecode, so it needs `(f())` parens to not tail-spread on recompile.
            bool lastIsMultretSpread = false;
            const LiftedInstruction *lastRetDef = nullptr; // def of the last return value, for the IsMultretCall gate
            // latest instruction an earlier return value read an upvalue or global at; -1 when none did
            int32_t earlierObservableRead = -1;
            const auto metamethodCapable = [](LiftedOperation op) {
                switch (op) {
                case LiftedOperation::ADD:
                case LiftedOperation::ADDK:
                case LiftedOperation::SUB:
                case LiftedOperation::SUBK:
                case LiftedOperation::SUBRK:
                case LiftedOperation::MUL:
                case LiftedOperation::MULK:
                case LiftedOperation::DIV:
                case LiftedOperation::DIVK:
                case LiftedOperation::DIVRK:
                case LiftedOperation::IDIV:
                case LiftedOperation::IDIVK:
                case LiftedOperation::MOD:
                case LiftedOperation::MODK:
                case LiftedOperation::POW:
                case LiftedOperation::POWK:
                case LiftedOperation::CONCAT:
                case LiftedOperation::LENGTH:
                case LiftedOperation::MINUS:
                case LiftedOperation::GETTABLE:
                case LiftedOperation::GETTABLEKS:
                case LiftedOperation::GETTABLEN:
                case LiftedOperation::GETUDATAKS:
                    return true;
                default:
                    return false;
                }
            };
            if (m_currentFunction->implicitUses.contains(&inst)) {
                for (int32_t ver : m_currentFunction->implicitUses.at(&inst)) {
                    LiftedOperand op;
                    op.type = LiftedOperandType::Register;
                    op.value.reg = inst.operands[0].value.reg + (int)rets.size();
                    op.ssaVersion = ver;

                    auto def = m_currentFunction->GetDefinition(op);
                    if (def &&
                        (def->operation == LiftedOperation::CALL || def->operation == LiftedOperation::CALLFB || def->operation == LiftedOperation::NAMECALL)) {
                        int32_t callIdx = (def->operation == LiftedOperation::NAMECALL) ? def->instructionIndex + 2 : def->instructionIndex;
                        // the NAMECALL path skips ahead to the paired CALL (+2). On malformed bytecode that
                        // slot may be out of range or carry a different op with fewer operands, so guard the
                        // index and the operands[2] read; fall back to a normal value lift if it doesn't hold.
                        const auto &liftedInsts = m_currentFunction->lpLiftedFunction->instructions;
                        if (callIdx >= 0 && static_cast<size_t>(callIdx) < liftedInsts.size() && liftedInsts[callIdx].operands.size() > 2 &&
                            liftedInsts[callIdx].operands[2].value.imm.n == 0) {
                            rets.push_back(LiftCall(*def, def->instructionIndex, true));
                            lastIsMultretSpread = true;
                            break;
                        }
                    }
                    // An earlier return value read after this one ran can observe its metamethod
                    // (`return calls, result.value`), so the later chain stays a statement-local.
                    if (!rets.empty() && def && def->instructionIndex < earlierObservableRead && metamethodCapable(def->operation) &&
                        !m_emission.Emitted(def->instructionIndex)) {
                        const bool isNew = !m_definedRegisters.contains(op.value.reg);
                        auto value = LiftExpression(op);
                        auto target = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(ResolveVariableName(op)));
                        statements.push_back(
                            isNew ? Fission::MakeShared<VariableDeclarationNode>(target, value)
                                  : std::shared_ptr<Statement>(Fission::MakeShared<AssignmentStatementNode>(target, value))
                        );
                        m_emission.MarkEmitted(def->instructionIndex);
                        rets.push_back(target);
                        lastIsMultretSpread = false;
                        lastRetDef = def;
                    } else {
                        rets.push_back(LiftExpression(op));
                        lastIsMultretSpread = false;
                        lastRetDef = def;
                    }
                    if (def && (def->operation == LiftedOperation::GETUPVAL || def->operation == LiftedOperation::GETGLOBAL))
                        earlierObservableRead = (std::max)(earlierObservableRead, def->instructionIndex);
                }
            }

            // `return (f())` / `return a, (f())`: a multiret call inlined as the LAST return value was
            // truncated to one value (its bytecode retcount was fixed, else it would have taken the
            // spread path above). A bare `return f()` tail-spreads, changing the returned arity, so mark
            // the call to render parenthesized. IsMultretCall skips single-return fast builtins so
            // `return buffer.readu8(p)` stays bare. Earlier values sit in comma slots that already truncate.
            // a recovered call landing above its result register reaches the return through a copy
            const bool copiesLocal = rets.size() == 1 && lastRetDef && lastRetDef->operation == LiftedOperation::MOVE && lastRetDef->operands.size() > 1 &&
                                     lastRetDef->operands[1].type == LiftedOperandType::Register &&
                                     lastRetDef->operands[1].value.reg < lastRetDef->operands[0].value.reg && NodeAs<IdentifierExpressionNode>(rets.back());
            const bool loadsUpvalue = rets.size() == 1 && lastRetDef && lastRetDef->operation == LiftedOperation::GETUPVAL;
            for (int hops = 0; lastRetDef && lastRetDef->operation == LiftedOperation::MOVE && lastRetDef->operands.size() > 1 &&
                               lastRetDef->operands[1].type == LiftedOperandType::Register && hops < 8;
                 ++hops)
                lastRetDef = m_currentFunction->GetDefinition(lastRetDef->operands[1]);
            if (!rets.empty() && !lastIsMultretSpread && lastRetDef && IsMultretCall(*lastRetDef, lastRetDef->instructionIndex)) {
                if (auto c = NodeCast<CallExpressionNode>(rets.back()))
                    c->bAdjustToOne = true;
                else if (auto n = NodeCast<NameCallExpressionNode>(rets.back()))
                    n->bAdjustToOne = true;
            }

            statements.push_back(Fission::MakeShared<ReturnStatementNode>(rets));
            if (inst.operands.size() > 2) {
                std::static_pointer_cast<ReturnStatementNode>(statements.back())->reachesEnd = inst.operands[2].value.imm.b;
                std::static_pointer_cast<ReturnStatementNode>(statements.back())->isEnd =
                    static_cast<size_t>(inst.instructionIndex) + 1 == m_currentFunction->lpLiftedFunction->instructions.size();
            }
            if (const auto uses = m_currentFunction->implicitUses.find(&inst); rets.size() > 1 && uses != m_currentFunction->implicitUses.end())
                if (const auto *made = m_currentFunction->GetDefinition({LiftedOperandType::Register, {inst.operands[0].value.reg}, uses->second.front()});
                    made &&
                    (made->operation != LiftedOperation::PHI ||
                     std::ranges::none_of(m_currentFunction->basicBlocks[static_cast<size_t>(BlockOf(&inst))].phiNodes, [&](const LiftedInstruction &phi) {
                         return &phi == made;
                     })))
                    std::static_pointer_cast<ReturnStatementNode>(statements.back())->firstValue = {inst.operands[0].value.reg, uses->second.front()};
            const auto &source = *m_currentFunction->lpLiftedFunction->lpDeserialized;
            std::static_pointer_cast<ReturnStatementNode>(statements.back())->ownLine =
                !rets.empty() && source.LineAt(inst.instructionIndex).value_or(-1) > source.LineAt(inst.instructionIndex - 1).value_or(-1);
            if (rets.size() == 1 && inst.operands.size() > 1 && inst.operands[1].value.imm.n == 2) {
                std::static_pointer_cast<ReturnStatementNode>(statements.back())->valueRegister = inst.operands[0].value.reg;
                std::static_pointer_cast<ReturnStatementNode>(statements.back())->copiesLocal = copiesLocal;
                std::static_pointer_cast<ReturnStatementNode>(statements.back())->loadsUpvalue = loadsUpvalue;
            }
            break;
        }
        case LiftedOperation::CALL:
        case LiftedOperation::CALLFB:
        case LiftedOperation::NAMECALL: {
            auto callExpr = LiftCall(inst, i, false);
            const auto &resultInst = inst.operation == LiftedOperation::NAMECALL ? m_currentFunction->lpLiftedFunction->instructions[i + 2] : inst;

            std::vector<std::shared_ptr<Expression>> lhs;
            std::vector<SSARef> defs;
            if (const auto it = m_defsByInstruction.find(&resultInst); it != m_defsByInstruction.end())
                defs = it->second;
            std::ranges::sort(defs, [](auto &a, auto &b) { return a.regIndex < b.regIndex; });
            // results bind by position, so unused ones before a used one still take a slot; an unread debug local still declares
            int32_t lastUsed = -1;
            for (const auto &ref : defs)
                if (m_currentFunction->UseCount(ref) > 0 || m_referenceCapturedValues.contains(ref) || BeginsDebugLocal(resultInst, ref.regIndex) ||
                    OpensOuterCell(ref, BlockOf(&resultInst)))
                    lastUsed = ref.regIndex;
            // a call statement keeps no results; results kept and never read were `local x = f()`
            const bool keptUnread = lastUsed < 0 && resultInst.operands.size() > 2 && resultInst.operands[2].value.imm.n > 1;
            // a fixed count of results is the count the source bound: trailing unread ones still take their slots
            const int32_t lastRead = lastUsed;
            const bool fixedResults = resultInst.operation != LiftedOperation::NAMECALL && resultInst.operands.size() > 2 && resultInst.operands[2].value.imm.n > 2;
            if (keptUnread || (fixedResults && lastUsed >= 0))
                for (const auto &ref : defs)
                    lastUsed = (std::max)(lastUsed, static_cast<int32_t>(ref.regIndex));

            std::erase_if(defs, [&](const SSARef &ref) { return ref.regIndex > lastUsed; });
            bool declares = true;
            lhs = FoldMultiAssignment(resultInst, callExpr, defs, statements, declares);
            const bool folded = !lhs.empty();
            if (!folded)
                for (const auto &ref : defs)
                    lhs.push_back(
                        Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(
                            keptUnread || ref.regIndex > lastRead ? std::format("unused{}_{}", ref.regIndex, ref.version)
                                       : ResolveVariableName({LiftedOperandType::Register, {ref.regIndex}, ref.version})
                        ))
                    );
            for (size_t r = 0; !folded && !keptUnread && r < defs.size(); ++r)
                if (auto &result = *NodeAs<IdentifierExpressionNode>(lhs[r])->identifier; !(result.bTemporary = IsTemporary(defs[r]))) {
                    result.reg = defs[r].regIndex;
                    result.bCopiedMerge =
                        FeedsMerge(*m_currentFunction, {LiftedOperandType::Register, {defs[r].regIndex}, defs[r].version}) && KeptInLocal(defs[r]);
                }

            // results landing in registers whose older named values all sit in closed sibling scopes are new locals
            const auto *deserializedProto = m_currentFunction->lpLiftedFunction->lpDeserialized;
            const auto holdsValue = [&](const SSARef &ref) { return m_definedRegisters.contains(ref.regIndex); };
            const bool freshResult = !folded && !keptUnread && deserializedProto->locvars.empty() && BlockOf(&inst) >= 0 &&
                                     std::ranges::any_of(defs, holdsValue) && std::ranges::all_of(defs, [&](const SSARef &ref) {
                                         return !m_capturedVariableWrites.contains(ref) && ref.regIndex >= deserializedProto->numparams &&
                                                (!holdsValue(ref) || !OlderLocalEncloses(ref, BlockOf(&inst)) ||
                                                 (UnreadValue(ref) && TakenFromTop(ReachingDefinition(ref, BlockOf(&inst)), ref)));
                                     });
            // results merges join with what the registers held go to the variables there: a loop's own test reads them above the call
            const bool joined =
                !folded && !keptUnread && !freshResult && !defs.empty() && BlockOf(&inst) >= 0 && std::ranges::all_of(defs, [&](const SSARef &ref) {
                    return holdsValue(ref) && JoinsValueFromElsewhere(ref, BlockOf(&inst), resultInst.instructionIndex);
                });
            std::vector<std::shared_ptr<Expression>> retTypes;
            if (!folded)
                for (size_t r = 0; r < defs.size(); ++r)
                    if (const auto typed = m_currentFunction->typedLocalInitializers.find({resultInst.instructionIndex, defs[r].regIndex});
                        typed != m_currentFunction->typedLocalInitializers.end()) {
                        retTypes.resize(defs.size());
                        retTypes[r] = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(typed->second));
                    }
            if (!lhs.empty()) {
                if (auto callNode = NodeCast<CallExpressionNode>(callExpr)) {
                    callNode->rets = lhs;
                    callNode->retTypes = retTypes;
                    if (folded || keptUnread || freshResult || joined)
                        callNode->bIsLocalDeclaration = !joined && (declares || keptUnread || freshResult);
                    callNode->retRegister = inst.operands[0].value.reg;
                } else if (auto nameCallNode = NodeCast<NameCallExpressionNode>(callExpr)) {
                    nameCallNode->rets = lhs;
                    nameCallNode->retTypes = retTypes;
                    if (folded || keptUnread || freshResult || joined)
                        nameCallNode->bIsLocalDeclaration = !joined && (declares || keptUnread || freshResult);
                    nameCallNode->retRegister = inst.operands[0].value.reg;
                }
            }

            statements.push_back(Fission::MakeShared<ExpressionStatementNode>(callExpr));

            m_emission.MarkEmitted(resultInst.instructionIndex);

            if (inst.operation == LiftedOperation::NAMECALL) {
                m_emission.MarkEmitted(i);
                m_emission.MarkEmitted(i + 1);
                m_emission.MarkEmitted(i + 2);
            }
            break;
        }

        case LiftedOperation::DUPCLOSURE: {
            const auto &k = ConstantAt(inst.operands[1].value.imm.k);
            const auto duplicatedFunction = std::get<LuauProto>(k.constantData);
            // A proto that names itself as its own child cannot be a real closure. Lifting it would
            // re-enter this function forever; reject the sample instead.
            if (duplicatedFunction == m_currentFunction->lpLiftedFunction->lpDeserialized)
                throw Fission::DecompilerError("malformed bytecode: closure refers to its own prototype");

            AnalyzedFunction *targetFunc = FindChildFunction(*m_currentFunction, duplicatedFunction->bytecodeId);
            if (targetFunc)
                PrepareChild(*targetFunc);
            // as NEWCLOSURE: a malformed closure constant can name a proto with no matching lifted child;
            // the code below dereferences targetFunc, so drop the sample rather than null-deref.
            if (!targetFunc)
                throw Fission::DecompilerError("malformed bytecode: DUPCLOSURE proto is not a lifted child function");

            if (duplicatedFunction->numparams >= 1 && IsSingleUseClassMemberValue(m_currentFunction, inst.operands[0].value.reg, inst.operands[0].ssaVersion))
                targetFunc->SetReceiverName(0, "self");

            // walk trailing CAPTUREs; "propagate" = rename the source reg to the upvalue's debug name
            // instead of emitting `local up = source`. needs: debug name + VAL/REF capture + register source.
            struct CaptureAction {
                LiftedInstruction *capInst;
                std::string upName;
                bool hasDebugName;
                bool willPropagate;
            };
            std::vector<CaptureAction> captureActions;
            bool capturesSelf = false;

            // one declaration serves every site that shares the closure
            const auto sites = m_sharedClosures.find(inst.operands[1].value.imm.k);
            std::string funcName = sites != m_sharedClosures.end() && sites->second.count > 1 ? GetFunctionName(duplicatedFunction)
                                                                                              : ClosureName(inst.operands[0], *duplicatedFunction, *targetFunc);
            if (const auto name = m_currentFunction->ssaOverrides.find({inst.operands[0].value.reg, inst.operands[0].ssaVersion});
                name != m_currentFunction->ssaOverrides.end())
                funcName = name->second;
            const std::string spelled = funcName;
            funcName = DisambiguateClosureName(
                *m_currentFunction, *targetFunc, m_globalNames, inst.operands[0], duplicatedFunction->bytecodeId, opensVariable(inst), std::move(funcName)
            );
            if (funcName != spelled)
                RenameCell({inst.operands[0].value.reg, inst.operands[0].ssaVersion}, spelled, funcName);

            const int32_t constantIndex = inst.operands[1].value.imm.k;

            size_t capIdx = 0;
            while (i + 1 + capIdx < m_currentFunction->lpLiftedFunction->instructions.size()) {
                auto &cap = m_currentFunction->lpLiftedFunction->instructions[i + 1 + capIdx];
                if (cap.operation != LiftedOperation::CAPTURE)
                    break;

                CaptureAction action{};
                action.capInst = &cap;
                action.hasDebugName = duplicatedFunction->upvalueNames.size() > capIdx;
                action.upName = targetFunc->GetUpvalueName(capIdx);

                const int captureMode = cap.operands[0].value.imm.n;
                const bool srcIsRegister = cap.operands.size() >= 2 && cap.operands[1].type == LiftedOperandType::Register;
                // VAL/REF capture's upvalue IS its source local (VAL = stable snapshot, REF = shared cell).
                // alias to the source's name, never emit `local uv_N = source`: those collide across
                // sibling closures (all number from 0) and, for REF, desync later writes.
                // A `local function` capturing itself reads the register it is being stored into.
                const bool selfCapture = cap.operands[1].value.reg == inst.operands[0].value.reg && cap.operands[1].ssaVersion == inst.operands[0].ssaVersion &&
                                         !m_currentFunction->IsConsumedByPhi(inst.operands[0]);
                // `y = function() return y end` stores to a variable that is there: the closure holds that one
                const bool holdsOpen = selfCapture && (IsParameterRegister(inst.operands[0].value.reg) ||
                                                       m_capturedVariableWrites.contains({inst.operands[0].value.reg, inst.operands[0].ssaVersion}));
                // by value it is the closure's own, whatever its register holds after a merge
                const bool holdsSelf = captureMode == LCT_VAL && cap.operands[1].value.reg == inst.operands[0].value.reg &&
                                       cap.operands[1].ssaVersion == inst.operands[0].ssaVersion;
                if ((selfCapture && !holdsOpen) || holdsSelf)
                    capturesSelf = true;
                if ((captureMode == 0 || captureMode == 1) && srcIsRegister)
                    action.upName = holdsOpen     ? ResolveVariableName(inst.operands[0], false)
                                    : selfCapture ? funcName
                                                  : m_currentFunction->GetVarName(cap.operands[1].value.reg, cap.operands[1].ssaVersion);
                else if (captureMode == 2)
                    action.upName = m_currentFunction->GetUpvalueName(cap.operands[1].value.reg);

                // with a debug name, rename the source reg too so both read the meaningful name.
                action.willPropagate = action.hasDebugName && (captureMode == 0 || captureMode == 1) && srcIsRegister;

                // resolve the closure's GETUPVAL: VAL/REF (0/1) -> alias above; LCT_UPVAL (2) -> parent's
                // upvalue at that index. override survives the sub-lift's PopulateNames().
                if (((captureMode == 0 || captureMode == 1) && srcIsRegister) || captureMode == 2)
                    targetFunc->SetUpvalueNameOverride(static_cast<int32_t>(capIdx), action.upName);

                captureActions.push_back(action);
                m_emission.MarkEmitted(i + 1 + capIdx);
                ++capIdx;
            }

            // apply renames before lifting sub-exprs so neighbours/inner-lift agree. write ssaOverrides
            // directly (beats globalRegNames' default `argN`); SetVariableName is lowest-priority and
            // would be shadowed for arg registers.
            for (const auto &act : captureActions) {
                if (!act.willPropagate)
                    continue;
                const auto &srcOp = act.capInst->operands[1];
                m_currentFunction->ssaOverrides.Set(SSARef{static_cast<uint8_t>(srcOp.value.reg), srcOp.ssaVersion}, act.upName);
                if (srcOp.value.reg < m_currentFunction->lpLiftedFunction->lpDeserialized->numparams && IsValidLuauIdent(act.upName))
                    m_currentFunction->SetGlobalName(srcOp.value.reg, act.upName);
                m_currentFunction->namesFromUpvalues.insert(act.upName);
            }

            if (m_sharedClosures[inst.operands[1].value.imm.k].count <= 1 && isUnobservedInlineCopy(inst, duplicatedFunction)) {
                m_emission.MarkEmitted(i);
                break;
            }

            {
                std::vector<std::pair<std::string, int32_t>> lambdaCaptures;
                for (const auto &action : captureActions)
                    lambdaCaptures.emplace_back(action.upName, EffectiveCaptureMode(*action.capInst));
                if (TryLambdaLiftClosure(inst, i, *targetFunc, *duplicatedFunction, lambdaCaptures, capturesSelf, funcName, statements))
                    break;
            }
            auto bodyBlock = Fission::MakeShared<BlockStatementNode>();
            DeferChildLift(*targetFunc, bodyBlock);

            if (const auto name = m_currentFunction->ssaOverrides.find({inst.operands[0].value.reg, inst.operands[0].ssaVersion});
                name != m_currentFunction->ssaOverrides.end())
                funcName = name->second;
            // Pin the closure name to *this* SSA version only. Using
            // SetGlobalName here would cause every later reuse of the same
            // register (e.g. the return slot of a `pcall(closure)`) to keep
            // calling that value by the closure's name.
            // BUT NOT when this version is a phi input (a branch value of `local v = if c then <closure>
            // else e`): its value merges into the named local, so it must inherit that name. Pinning the
            // anon name here makes the closure's own assignment resolve to `anon_N = function`; a bare
            // global that drops the merge target, leaving the local nil.
            const bool outlivesLoop = ReadAfterEnclosingLoop(*m_currentFunction, inst, inst.operands[0]);
            const bool fillsDeclaration = m_definedRegisters.contains(inst.operands[0].value.reg) && ClassifyRegisterWrite(inst).fills;
            const bool feedsMerge = FeedsMerge(*m_currentFunction, inst.operands[0]);
            const bool reassigns = writesOpenVariable(inst);
            if (!feedsMerge && !outlivesLoop && !fillsDeclaration && !reassigns)
                m_currentFunction->SetVariableName(inst.operands[0].value.reg, inst.operands[0].ssaVersion, funcName);

            std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>> argNames;
            for (int j = 0; j < duplicatedFunction->numparams; ++j) {
                std::string argName = targetFunc->GetVarName(j, 0);
                if (argName.empty() || argName == std::format("v{}", j))
                    argName = std::format("a{}", j);

                auto identifier = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(argName));
                DeferChildParam(j, identifier->identifier);
                if (auto n = Deserializer::TryGetTypeName(duplicatedFunction, j)) {
                    argNames[j] = Fission::MakeShared<FunctionArgumentExpression>(
                        identifier, Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(*n))
                    );
                } else {
                    argNames[j] = Fission::MakeShared<FunctionArgumentExpression>(identifier, std::nullopt);
                }
            }

            if (targetFunc->lpLiftedFunction->lpDeserialized->isvararg) /* marker indicates vararg is required at the end of the function's arguments. */
                argNames[duplicatedFunction->numparams] = Fission::MakeShared<FunctionArgumentExpression>(
                    Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>("...")), std::nullopt
                ); // insert vararg.

            // literally almost the same handler as NEWCLOSURE.

            auto fnDecl =
                Fission::MakeShared<FunctionDeclarationNode>(funcName, duplicatedFunction->numparams, argNames, duplicatedFunction->isvararg, bodyBlock, true);
            fnDecl->bNative = (duplicatedFunction->flags & LPF_NATIVE_FUNCTION) != 0;
            fnDecl->bAnonymousInSource = !duplicatedFunction->debugName && !duplicatedFunction->lineinfo.empty();
            fnDecl->bCapturesSelf = capturesSelf;
            fnDecl->protoId = duplicatedFunction->bytecodeId;
            for (const auto &capture : captureActions) {
                fnDecl->capturedNames.insert(capture.upName);
                if (EffectiveCaptureMode(*capture.capInst) == LCT_VAL)
                    fnDecl->valueCaptures.insert(capture.upName);
            }
            auto &shared = m_sharedClosures[constantIndex];
            auto &saveWhere = inst.operands[0];
            const SSARef saved{static_cast<uint8_t>(saveWhere.value.reg), saveWhere.ssaVersion};
            const bool cellValue = m_referenceCapturedValues.contains(saved);
            const bool storesShared = cellValue || m_currentFunction->IsConsumedByPhi(saveWhere);
            const auto sharedClosureName = [&] {
                const std::string base = storesShared ? GetFunctionName(duplicatedFunction) : funcName;
                const auto occupied = [&](const std::string &candidate) {
                    return m_currentFunction->enclosingNames.contains(candidate) || m_globalNames.contains(candidate) ||
                           std::ranges::any_of(m_currentFunction->variableNames, [&](const auto &entry) { return entry.second == candidate; }) ||
                           std::ranges::any_of(m_currentFunction->ssaOverrides, [&](const auto &entry) { return entry.second == candidate; }) ||
                           std::ranges::any_of(m_currentFunction->globalRegNames, [&](const auto &entry) { return entry.second == candidate; }) ||
                           std::ranges::any_of(m_currentFunction->upvalueNames, [&](const auto &entry) { return entry.second == candidate; });
                };
                if (storesShared ? !occupied(base) : !m_definedRegisters.contains(saveWhere.value.reg))
                    return base;
                std::string name = std::format("{}_2", base);
                for (size_t suffix = 2; occupied(name); ++suffix)
                    name = std::format("{}_{}", base, suffix);
                return name;
            };
            std::shared_ptr<Expression> stored = fnDecl;
            const bool sharesDeclaration = shared.count > 1 && (duplicatedFunction->nups == 0 || shared.sameCaptures);
            if (sharesDeclaration) {
                if (shared.name.empty())
                    shared.name = sharedClosureName();
                const auto cache = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(shared.name));
                stored = cache;
                if (duplicatedFunction->nups > 0) {
                    fnDecl->bAnonymousInline = true;
                    fnDecl->bIsLocalDeclaration = false;
                    statements.push_back(Fission::MakeShared<AssignmentStatementNode>(cache, Fission::MakeShared<BinaryExpressionNode>("or", cache, fnDecl)));
                } else if (!shared.declaration) {
                    fnDecl->functionName = shared.name;
                    shared.declaration = fnDecl;
                }
                // a closure that captured the variable can change it between two reads
                if (!cellValue)
                    m_valueTermOverrides[saved] = cache;
                m_emission.MarkEmitted(i);
                if (!storesShared) {
                    m_currentFunction->ssaOverrides.Set(saved, shared.name);
                    break;
                }
            }
            if (!sharesDeclaration && RenderClosureInPlace(inst, fnDecl, !duplicatedFunction->debugName.has_value(), capturesSelf))
                break;

            if (!sharesDeclaration && m_deferToConditionInline.contains(&inst)) {
                fnDecl->bAnonymousInline = true;
                fnDecl->bIsLocalDeclaration = false;
                m_inlineableClosures[SSARef{static_cast<uint8_t>(saveWhere.value.reg), saveWhere.ssaVersion}] = fnDecl;
                m_emission.MarkEmitted(i);
                break;
            }

            // If the closure has a single use that is a call argument, park
            // it in the inline-substitution map and skip emitting a top-level
            // `local function name(...) ... end` declaration entirely.
            // Table-field uses (SETTABLE*) are intentionally excluded: the
            // structurer can duplicate merge blocks into multiple predecessors,
            // so a "single" SETTABLEKS in IR may emit multiple times. The
            // inline map is consumed-and-erased on first lookup, so later
            // emissions resolve to an unbound register name. Emitting as a
            // proper named declaration sidesteps that.
            if (!sharesDeclaration &&
                (IsSingleUseCallArgument(m_currentFunction, saveWhere.value.reg, saveWhere.ssaVersion) ||
                 IsSingleUseClassMemberValue(m_currentFunction, saveWhere.value.reg, saveWhere.ssaVersion)) &&
                !CapturesStaleAt(inst, SoleUser({static_cast<uint8_t>(saveWhere.value.reg), saveWhere.ssaVersion}))) {
                fnDecl->bAnonymousInline = true;
                fnDecl->bIsLocalDeclaration = false;
                m_inlineableClosures[SSARef{static_cast<uint8_t>(saveWhere.value.reg), saveWhere.ssaVersion}] = fnDecl;
                break;
            }

            // Preserve phi targets and assignments to active debug locals.
            const auto localName = activeLocalName(inst, saveWhere);
            // a later write into a by-reference capture assigns the captured local whether or not a debug range opened it
            const bool cellWrite = m_capturedVariableWrites.contains({saveWhere.value.reg, saveWhere.ssaVersion});
            if (feedsMerge || cellWrite ||
                (!holdsItself(inst) && (outlivesLoop || fillsDeclaration || reassigns ||
                                        (m_definedRegisters.contains(saveWhere.value.reg) && (localName || IsParameterRegister(saveWhere.value.reg)))))) {
                // the values merges join this one with carry one name
                if (localName && !JoinsValueFromElsewhere({saveWhere.value.reg, saveWhere.ssaVersion}, BlockOf(&inst), inst.instructionIndex)) {
                    m_currentFunction->SetVariableName(saveWhere.value.reg, saveWhere.ssaVersion, *localName);
                    if (const auto users = m_currentFunction->users.find({saveWhere.value.reg, saveWhere.ssaVersion}); users != m_currentFunction->users.end())
                        for (const auto *user : users->second)
                            if (user->operation == LiftedOperation::PHI && !user->operands.empty())
                                m_currentFunction->SetVariableName(user->operands[0].value.reg, user->operands[0].ssaVersion, *localName);
                }
                if (!sharesDeclaration) {
                    fnDecl->bAnonymousInline = true;
                    fnDecl->bIsLocalDeclaration = false;
                }
                // a merged value defined ahead of its merges opens the variable nothing declared yet; inside an arm, the
                // merge's hoist declares it. `local f = function` would hide a self-reference.
                if (!cellWrite && !fillsDeclaration && (!m_definedRegisters.contains(saveWhere.value.reg) || RegisterHeldOtherVariable(inst, saveWhere)) &&
                    !m_hoistedRegisters.contains(saveWhere.value.reg) && DominatesMerges(inst, saveWhere)) {
                    statements.push_back(Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(ResolveVariableName(saveWhere))));
                    m_definedRegisters.insert(saveWhere.value.reg);
                }
                const auto assigned = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(ResolveVariableName(saveWhere)));
                assigned->identifier->bHeldRegister = fillsDeclaration;
                statements.push_back(Fission::MakeShared<AssignmentStatementNode>(assigned, stored));
                break;
            }

            if (sharesDeclaration) {
                m_currentFunction->SetVariableName(saveWhere.value.reg, saveWhere.ssaVersion, funcName);
                statements.push_back(
                    Fission::MakeShared<VariableDeclarationNode>(
                        Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(ResolveVariableName(saveWhere))), stored
                    )
                );
                m_definedRegisters.insert(saveWhere.value.reg);
                break;
            }
            statements.push_back(fnDecl);

            NameGlobalFunction(inst, *fnDecl);

            if (auto fDec = NodeCast<FunctionDeclarationNode>(statements.back()); fDec->bIsLocalDeclaration) {
                m_definedRegisters.insert(inst.operands[0].value.reg);
                m_currentFunction->SetVariableName(inst.operands[0].value.reg, inst.operands[0].ssaVersion, funcName);
            }

            break;
        }
        case LiftedOperation::NEWCLOSURE: {
            int protoIdx = inst.operands[1].value.imm.k;
            const auto proto = m_currentFunction->lpLiftedFunction->lpDeserialized->subfunctions[protoIdx];
            // A self-referential child proto makes the pending-lift worklist re-lift this function
            // forever. Real closures never create themselves this way, so reject it.
            if (proto == m_currentFunction->lpLiftedFunction->lpDeserialized)
                throw Fission::DecompilerError("malformed bytecode: closure refers to its own prototype");

            AnalyzedFunction *targetFunc = FindChildFunction(*m_currentFunction, proto->bytecodeId);
            if (targetFunc)
                PrepareChild(*targetFunc);
            // valid bytecode references a NEWCLOSURE proto that is a direct child (lifted into
            // innerFunctions, matched by bytecodeId). A malformed subfunction reference can point at an
            // unrelated proto with no matching inner function; the code below dereferences targetFunc, so
            // drop the sample rather than null-deref.
            if (!targetFunc)
                throw Fission::DecompilerError("malformed bytecode: NEWCLOSURE proto is not a lifted child function");

            // A class method's closure (its sole use is a NEWCLASSMEMBER value) has an implicit receiver in
            // register 0. Force it to `self` BEFORE the body is sub-lifted so the parameter declaration and
            // every body reference resolve identically (the override survives PopulateNames()).
            if (proto->numparams >= 1 && IsSingleUseClassMemberValue(m_currentFunction, inst.operands[0].value.reg, inst.operands[0].ssaVersion))
                targetFunc->SetReceiverName(0, "self");

            // See DUPCLOSURE: only inline single-use call arguments. Table-field uses
            // emit as a proper named declaration to survive merge-block duplication.
            struct CaptureAction {
                LiftedInstruction *capInst;
                std::string upName;
                bool hasDebugName;
                bool willPropagate;
            };
            std::vector<CaptureAction> captureActions;
            bool capturesSelf = false;

            std::string funcName = ClosureName(inst.operands[0], *proto, *targetFunc);
            if (const auto name = m_currentFunction->ssaOverrides.find({inst.operands[0].value.reg, inst.operands[0].ssaVersion});
                name != m_currentFunction->ssaOverrides.end())
                funcName = name->second;
            const std::string spelled = funcName;
            funcName = DisambiguateClosureName(
                *m_currentFunction, *targetFunc, m_globalNames, inst.operands[0], proto->bytecodeId, opensVariable(inst), std::move(funcName)
            );
            if (funcName != spelled)
                RenameCell({inst.operands[0].value.reg, inst.operands[0].ssaVersion}, spelled, funcName);

            size_t capIdx = 0;
            while (i + 1 + capIdx < m_currentFunction->lpLiftedFunction->instructions.size()) {
                auto &cap = m_currentFunction->lpLiftedFunction->instructions[i + 1 + capIdx];
                if (cap.operation != LiftedOperation::CAPTURE)
                    break;

                CaptureAction action{};
                action.capInst = &cap;
                action.hasDebugName = proto->upvalueNames.size() > capIdx;
                action.upName = targetFunc->GetUpvalueName(capIdx);

                const int captureMode = cap.operands[0].value.imm.n;
                const bool srcIsRegister = cap.operands.size() >= 2 && cap.operands[1].type == LiftedOperandType::Register;
                // VAL/REF capture's upvalue IS its source local (VAL = stable snapshot, REF = shared cell).
                // alias to the source's name, never emit `local uv_N = source`: those collide across
                // sibling closures (all number from 0) and, for REF, desync later writes.
                // A `local function` capturing itself reads the register it is being stored into.
                const bool selfCapture = cap.operands[1].value.reg == inst.operands[0].value.reg && cap.operands[1].ssaVersion == inst.operands[0].ssaVersion &&
                                         !m_currentFunction->IsConsumedByPhi(inst.operands[0]);
                // `y = function() return y end` stores to a variable that is there: the closure holds that one
                const bool holdsOpen = selfCapture && (IsParameterRegister(inst.operands[0].value.reg) ||
                                                       m_capturedVariableWrites.contains({inst.operands[0].value.reg, inst.operands[0].ssaVersion}));
                // by value it is the closure's own, whatever its register holds after a merge
                const bool holdsSelf = captureMode == LCT_VAL && cap.operands[1].value.reg == inst.operands[0].value.reg &&
                                       cap.operands[1].ssaVersion == inst.operands[0].ssaVersion;
                if ((selfCapture && !holdsOpen) || holdsSelf)
                    capturesSelf = true;
                if ((captureMode == 0 || captureMode == 1) && srcIsRegister)
                    action.upName = holdsOpen     ? ResolveVariableName(inst.operands[0], false)
                                    : selfCapture ? funcName
                                                  : m_currentFunction->GetVarName(cap.operands[1].value.reg, cap.operands[1].ssaVersion);
                else if (captureMode == 2)
                    action.upName = m_currentFunction->GetUpvalueName(cap.operands[1].value.reg);

                // with a debug name, rename the source reg too so both read the meaningful name.
                action.willPropagate = action.hasDebugName && (captureMode == 0 || captureMode == 1) && srcIsRegister;

                // resolve the closure's GETUPVAL: VAL/REF (0/1) -> alias above; LCT_UPVAL (2) -> parent's
                // upvalue at that index. override survives the sub-lift's PopulateNames().
                if (((captureMode == 0 || captureMode == 1) && srcIsRegister) || captureMode == 2)
                    targetFunc->SetUpvalueNameOverride(static_cast<int32_t>(capIdx), action.upName);

                captureActions.push_back(action);
                m_emission.MarkEmitted(i + 1 + capIdx);
                ++capIdx;
            }

            // See DUPCLOSURE for why ssaOverrides (and not SetVariableName).
            for (const auto &act : captureActions) {
                if (!act.willPropagate)
                    continue;
                const auto &srcOp = act.capInst->operands[1];
                m_currentFunction->ssaOverrides.Set(SSARef{static_cast<uint8_t>(srcOp.value.reg), srcOp.ssaVersion}, act.upName);
                if (srcOp.value.reg < m_currentFunction->lpLiftedFunction->lpDeserialized->numparams && IsValidLuauIdent(act.upName))
                    m_currentFunction->SetGlobalName(srcOp.value.reg, act.upName);
                m_currentFunction->namesFromUpvalues.insert(act.upName);
            }

            if (isUnobservedInlineCopy(inst, proto)) {
                m_emission.MarkEmitted(i);
                break;
            }

            {
                std::vector<std::pair<std::string, int32_t>> lambdaCaptures;
                for (const auto &action : captureActions)
                    lambdaCaptures.emplace_back(action.upName, EffectiveCaptureMode(*action.capInst));
                if (TryLambdaLiftClosure(inst, i, *targetFunc, *proto, lambdaCaptures, capturesSelf, funcName, statements))
                    break;
            }
            auto bodyBlock = Fission::MakeShared<BlockStatementNode>();
            DeferChildLift(*targetFunc, bodyBlock);
            // an upvalue-free NEWCLOSURE in a loop yields a distinct function each iteration; an optimizing compiler
            // only keeps that (instead of sharing one DUPCLOSURE) when the closure captures a loop local
            if (proto->nups == 0 && !(Chunk() && Chunk()->Unoptimized()) && static_cast<size_t>(BlockOf(&inst)) < m_loopsOfBlock.size() && !m_loopsOfBlock[BlockOf(&inst)].empty()) {
                const std::string anchor = std::format("identity_{}", proto->bytecodeId);
                auto cell = Fission::MakeShared<VariableDeclarationNode>(
                    Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(anchor)),
                    Fission::MakeShared<TableLiteralNode>(std::vector<std::shared_ptr<Expression>>{})
                );
                cell->bRetain = true;
                statements.push_back(cell);
                // the sink must not shadow a global the closure or its children read
                std::string sink = "_";
                while (NamesStringConstant(*proto, sink))
                    sink += "_";
                auto read = Fission::MakeShared<VariableDeclarationNode>(
                    Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(sink)),
                    Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(anchor))
                );
                read->bRetain = true;
                t_pendingChildLifts->back().prologue = read;
            }

            if (const auto name = m_currentFunction->ssaOverrides.find({inst.operands[0].value.reg, inst.operands[0].ssaVersion});
                name != m_currentFunction->ssaOverrides.end())
                funcName = name->second;

            std::unordered_map<int32_t, std::shared_ptr<FunctionArgumentExpression>> argNames;
            for (int j = 0; j < proto->numparams; ++j) {
                std::string argName = targetFunc->GetVarName(j, 0);
                if (argName.empty() || argName == std::format("v{}", j))
                    argName = std::format("a{}", j);

                auto identifier = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(argName));
                DeferChildParam(j, identifier->identifier);
                if (auto n = Deserializer::TryGetTypeName(proto, j)) {
                    argNames[j] = Fission::MakeShared<FunctionArgumentExpression>(
                        identifier, Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(*n))
                    );
                } else {
                    argNames[j] = Fission::MakeShared<FunctionArgumentExpression>(identifier, std::nullopt);
                }
            }

            if (targetFunc->lpLiftedFunction->lpDeserialized->isvararg) /* marker indicates vararg is required at the end of the function's arguments. */
                argNames[proto->numparams] = Fission::MakeShared<FunctionArgumentExpression>(
                    Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>("...")), std::nullopt
                ); // insert vararg.

            auto fnDecl = Fission::MakeShared<FunctionDeclarationNode>(funcName, proto->numparams, argNames, proto->isvararg, bodyBlock, true);
            fnDecl->bNative = (proto->flags & LPF_NATIVE_FUNCTION) != 0;
            fnDecl->bAnonymousInSource = !proto->debugName && !proto->lineinfo.empty();
            fnDecl->bCapturesSelf = capturesSelf;
            fnDecl->protoId = proto->bytecodeId;
            for (const auto &capture : captureActions) {
                fnDecl->capturedNames.insert(capture.upName);
                if (EffectiveCaptureMode(*capture.capInst) == LCT_VAL)
                    fnDecl->valueCaptures.insert(capture.upName);
            }
            if (RenderClosureInPlace(inst, fnDecl, !proto->debugName.has_value(), capturesSelf))
                break;

            auto &saveWhere = inst.operands[0];
            if (m_deferToConditionInline.contains(&inst)) {
                fnDecl->bAnonymousInline = true;
                fnDecl->bIsLocalDeclaration = false;
                m_inlineableClosures[SSARef{static_cast<uint8_t>(saveWhere.value.reg), saveWhere.ssaVersion}] = fnDecl;
                m_emission.MarkEmitted(i);
                break;
            }

            // See DUPCLOSURE: single-use call-arg closures collapse to an inline
            // `function(...) ... end` substituted at the use site. Table-field
            // uses are excluded; merge-block duplication can cause multiple
            // emissions, and the inline map is consumed-and-erased on first
            // lookup, so later emissions would resolve to an unbound name.
            // ...also a class method's closure (single use is a NEWCLASSMEMBER value): park it so the
            // class reconstruction can pull the literal into the class body as `function m(self) ... end`.
            const bool outlivesLoop = ReadAfterEnclosingLoop(*m_currentFunction, inst, saveWhere);
            const bool fillsDeclaration = m_definedRegisters.contains(saveWhere.value.reg) && ClassifyRegisterWrite(inst).fills;
            if (!m_capturedVariableWrites.contains({saveWhere.value.reg, saveWhere.ssaVersion}) &&
                (IsSingleUseCallArgument(m_currentFunction, saveWhere.value.reg, saveWhere.ssaVersion) ||
                 IsSingleUseClassMemberValue(m_currentFunction, saveWhere.value.reg, saveWhere.ssaVersion)) &&
                !CapturesStaleAt(inst, SoleUser({static_cast<uint8_t>(saveWhere.value.reg), saveWhere.ssaVersion}))) {
                fnDecl->bAnonymousInline = true;
                fnDecl->bIsLocalDeclaration = false;
                m_inlineableClosures[SSARef{static_cast<uint8_t>(saveWhere.value.reg), saveWhere.ssaVersion}] = fnDecl;
                break;
            }

            // Preserve phi targets and assignments to active debug locals.
            const auto localName = activeLocalName(inst, saveWhere);
            // a later write into a by-reference capture assigns the captured local whether or not a debug range opened it
            const bool cellWrite = m_capturedVariableWrites.contains({saveWhere.value.reg, saveWhere.ssaVersion});
            const bool feedsMerge = FeedsMerge(*m_currentFunction, saveWhere);
            if (feedsMerge || cellWrite ||
                (!holdsItself(inst) && (outlivesLoop || fillsDeclaration || writesOpenVariable(inst) ||
                                        (m_definedRegisters.contains(saveWhere.value.reg) && (localName || IsParameterRegister(saveWhere.value.reg)))))) {
                // the values merges join this one with carry one name
                if (localName && !JoinsValueFromElsewhere({saveWhere.value.reg, saveWhere.ssaVersion}, BlockOf(&inst), inst.instructionIndex)) {
                    m_currentFunction->SetVariableName(saveWhere.value.reg, saveWhere.ssaVersion, *localName);
                    if (const auto users = m_currentFunction->users.find({saveWhere.value.reg, saveWhere.ssaVersion}); users != m_currentFunction->users.end())
                        for (const auto *user : users->second)
                            if (user->operation == LiftedOperation::PHI && !user->operands.empty())
                                m_currentFunction->SetVariableName(user->operands[0].value.reg, user->operands[0].ssaVersion, *localName);
                }
                fnDecl->bAnonymousInline = true;
                fnDecl->bIsLocalDeclaration = false;
                // a merged value defined ahead of its merges opens the variable nothing declared yet; inside an arm, the
                // merge's hoist declares it. `local f = function` would hide a self-reference.
                if (!cellWrite && !fillsDeclaration && (!m_definedRegisters.contains(saveWhere.value.reg) || RegisterHeldOtherVariable(inst, saveWhere)) &&
                    !m_hoistedRegisters.contains(saveWhere.value.reg) && DominatesMerges(inst, saveWhere)) {
                    statements.push_back(Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(ResolveVariableName(saveWhere))));
                    m_definedRegisters.insert(saveWhere.value.reg);
                }
                const auto assigned = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(ResolveVariableName(saveWhere)));
                assigned->identifier->bHeldRegister = fillsDeclaration;
                statements.push_back(Fission::MakeShared<AssignmentStatementNode>(assigned, fnDecl));
                break;
            }

            // The compiler shares a function that takes nothing but itself, functions and the chunk's own locals, unless one of them is
            // written: this one takes the variable it is stored to, so that was.
            bool storesItself = false;
            const bool shareable = std::ranges::all_of(captureActions, [&](const CaptureAction &action) {
                const auto &source = action.capInst->operands[1];
                const int32_t mode = action.capInst->operands[0].value.imm.n;
                if (mode != LCT_UPVAL && source.value.reg == saveWhere.value.reg && source.ssaVersion == saveWhere.ssaVersion) {
                    storesItself |= mode == LCT_REF;
                    return mode == LCT_REF;
                }
                if (EffectiveCaptureMode(*action.capInst) != LCT_VAL)
                    return false;
                if (mode == LCT_UPVAL)
                    return true;
                const auto *held = m_currentFunction->GetDefinition(source);
                const int block = held ? BlockOf(held) : -1;
                return held && (held->operation == LiftedOperation::NEWCLOSURE || held->operation == LiftedOperation::DUPCLOSURE ||
                                (m_currentFunction->lpLiftedFunction->lpDeserialized->bIsMain && block >= 0 && m_loopsOfBlock[block].empty()));
            });
            // one that is written further on is new each time already
            const auto isOwn = [&](const uint8_t reg, const int32_t version) {
                return reg == saveWhere.value.reg && m_currentFunction->GetVarName(reg, version) == funcName;
            };
            const auto writtenAgain = [&] {
                return std::ranges::any_of(m_capturedVariableWrites, [&](const SSARef &value) { return isOwn(value.regIndex, value.version); }) ||
                       CaptureWritten(*m_currentFunction->lpLiftedFunction, static_cast<uint8_t>(saveWhere.value.reg), [&](const LiftedInstruction &capture) {
                           return isOwn(static_cast<uint8_t>(capture.operands[1].value.reg), capture.operands[1].ssaVersion);
                       });
            };
            if (storesItself && shareable && fnDecl->bIsLocalDeclaration && !writtenAgain()) {
                fnDecl->bAnonymousInline = fnDecl->bNewEachTime = true;
                fnDecl->bIsLocalDeclaration = false;
                m_definedRegisters.insert(saveWhere.value.reg);
                m_currentFunction->SetVariableName(saveWhere.value.reg, saveWhere.ssaVersion, funcName);
                statements.push_back(Fission::MakeShared<VariableDeclarationNode>(Fission::MakeShared<Identifier>(funcName)));
                statements.push_back(
                    Fission::MakeShared<AssignmentStatementNode>(
                        Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(funcName)), fnDecl
                    )
                );
                break;
            }

            statements.push_back(fnDecl);

            NameGlobalFunction(inst, *fnDecl);

            if (auto fDec = NodeCast<FunctionDeclarationNode>(statements.back());
                fDec->bIsLocalDeclaration && !feedsMerge) {
                m_definedRegisters.insert(inst.operands[0].value.reg);
                // Pin the closure name to this SSA version only - see DUPCLOSURE comment.
                m_currentFunction->SetVariableName(inst.operands[0].value.reg, inst.operands[0].ssaVersion, funcName);
            }

            break;
        }

        case LiftedOperation::MOVE: {
            // what the copy would work out may still raise
            const auto *worked = inst.operands[1].type == LiftedOperandType::Register ? m_currentFunction->GetDefinition(inst.operands[1]) : nullptr;
            if (m_registersShuffled && m_currentFunction->UseCount({inst.operands[0].value.reg, inst.operands[0].ssaVersion}) == 0 &&
                !(worked && CanOperationRaise(worked->operation) && ShouldInline(worked))) {
                m_emission.MarkEmitted(inst.instructionIndex);
                break;
            }
            // `x = x`
            if (inst.operands[1].type == LiftedOperandType::Register && inst.operands[1].value.reg == inst.operands[0].value.reg &&
                UnreadValue({static_cast<uint8_t>(inst.operands[0].value.reg), inst.operands[0].ssaVersion}))
                break;
            bool isNewDef = (!m_definedRegisters.contains(inst.operands[0].value.reg) && !AssignsCapturedOrphan(inst)) ||
                            DeclaresLocal(inst, inst.operands[0]) ||
                            (OnlyBoundsNumericFor(inst.operands[0]) && !BeginsDebugLocal(inst, inst.operands[0].value.reg));
            bool freshLocalWrite = false, heldWrite = false;
            const SSARef copied{static_cast<uint8_t>(inst.operands[0].value.reg), inst.operands[0].ssaVersion};
            const bool movesDown = inst.operands[1].type == LiftedOperandType::Register && inst.operands[1].value.reg > inst.operands[0].value.reg;
            // `local a, b = f(x).k, 1`: a lookup in a call's result not made for the top register
            const auto *lookup = movesDown ? LookupOver(copied) : nullptr;
            const bool lookedInto = lookup && SharesLine(inst, *lookup);
            const bool unnamed = m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty();
            if (!isNewDef && (unnamed || IsTemporary(copied)))
                if (const auto write = ClassifyRegisterWrite(inst); !write.defined && write.fresh) {
                    isNewDef = true;
                    freshLocalWrite = true;
                    // a value computed above and moved down into the slot a dead local freed: only a `local` statement does that
                    heldWrite = unnamed && write.held && movesDown && !lookedInto && !FillsLoopSlot(copied);
                }
            if (freshLocalWrite && m_registersShuffled && !m_phiConsumers.contains({inst.operands[0].value.reg, inst.operands[0].ssaVersion}) &&
                !m_currentFunction->ssaOverrides.contains({inst.operands[0].value.reg, inst.operands[0].ssaVersion}))
                m_currentFunction->ssaOverrides.Emplace({inst.operands[0].value.reg, inst.operands[0].ssaVersion},
                                                        std::format("v{}_{}", inst.operands[0].value.reg, inst.operands[0].ssaVersion));
            m_definedRegisters.insert(inst.operands[0].value.reg);

            auto target = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(ResolveVariableName(inst.operands[0])));
            target->identifier->bHeldRegister = heldWrite;
            auto val = LiftExpression(inst.operands[1], false);
            // a value folded into its copy can be a local's
            target->identifier->bTemporary = lookedInto || (!heldWrite && (NodeAs<IdentifierExpressionNode>(val) || movesDown) && IsTemporary(copied));
            target->identifier->bCopiedMerge = !target->identifier->bTemporary && FeedsMerge(*m_currentFunction, inst.operands[0]) && KeptInLocal(copied);

            if (auto valId = NodeCast<IdentifierExpressionNode>(val); valId && valId->identifier) {
                if (target->identifier->name == valId->identifier->name)
                    break;
            }
            // `local x = ...` binds the first vararg without parentheses; the declaration truncates
            // already, so the adjust-to-one wrapper would render as a redundant `local x = (...)`.
            if (isNewDef && val && val->nodeKind == ASTNodeKind::VarArgExpression)
                std::static_pointer_cast<VarArgExpression>(val)->bAdjustToOne = false;

            if (isNewDef) {
                auto declaration = Fission::MakeShared<VariableDeclarationNode>(target, val);
                declaration->declRegister = inst.operands[0].value.reg;
                target->identifier->reg = declaration->declRegister;
                if (inst.operands[1].type == LiftedOperandType::Register && inst.operands[1].value.reg > inst.operands[0].value.reg)
                    if (const auto *call = m_currentFunction->GetDefinition(inst.operands[1]);
                        call && (call->operation == LiftedOperation::CALL || call->operation == LiftedOperation::CALLFB) && call->operands.size() > 2 &&
                        call->operands[2].value.imm.n == 2)
                        declaration->listTemp = static_cast<int16_t>(ListFrame(*call, inst.operands[0].value.reg, inst.operands[1].value.reg));
                statements.push_back(declaration);
            } else {
                auto assignment = Fission::MakeShared<AssignmentStatementNode>(target, val);
                assignment->bFromCallTemp = (NodeCast<CallExpressionNode>(val) || NodeCast<NameCallExpressionNode>(val)) &&
                                            inst.operands[1].value.reg == inst.operands[0].value.reg + 1;
                statements.push_back(assignment);
            }
            break;
        }

        case LiftedOperation::FORNLOOP:
        case LiftedOperation::FORGLOOP:
            break;

        default:
        liftDefinition: {
            if (inst.operands.empty())
                break;
            if (inst.operands[0].type != LiftedOperandType::Register)
                break;

            if (forceDefinitions && block.lpTail && inst.operation == LiftedOperation::LOAD) {
                SSARef defRef{inst.operands[0].value.reg, inst.operands[0].ssaVersion};
                if (m_currentFunction->users.contains(defRef)) {
                    const auto &users = m_currentFunction->users.at(defRef);
                    bool onlyFeedsTerminator = !users.empty();
                    for (const auto *user : users) {
                        if (user != block.lpTail) {
                            onlyFeedsTerminator = false;
                            break;
                        }
                    }
                    if (onlyFeedsTerminator)
                        break;
                }
            }

            const auto *def = m_currentFunction->GetDefinition(inst.operands[0]);
            if (def == &inst) {
                const auto write = ClassifyRegisterWrite(inst);
                auto isDefined = write.defined;
                auto freshLocal = write.fresh;
                const bool fillsDeclaration = write.fills;
                const int32_t parameters = m_currentFunction->lpLiftedFunction->lpDeserialized->numparams;
                const SSARef currentRef{inst.operands[0].value.reg, inst.operands[0].ssaVersion};
                if (!isDefined && m_registersShuffled && !m_phiConsumers.contains(currentRef) &&
                    (freshLocal || inst.operands[0].value.reg < parameters) && !m_currentFunction->ssaOverrides.contains(currentRef))
                    m_currentFunction->ssaOverrides.Emplace(currentRef,
                                                            std::format("v{}_{}", inst.operands[0].value.reg, inst.operands[0].ssaVersion));
                // `x = x op y` over one register whose old value stands as its own statement updates that local
                if (const char *symbol = BinaryOperatorSymbol(inst.operation);
                    symbol && std::string_view(symbol) != "and" && std::string_view(symbol) != "or" && isDefined && inst.operands.size() > 2 &&
                    inst.operands[1].type == LiftedOperandType::Register && inst.operands[1].value.reg == inst.operands[0].value.reg)
                    if (const auto *previous = m_currentFunction->GetDefinition(inst.operands[1]);
                        previous && !ShouldInline(previous) && !m_splitBindings.contains({inst.operands[1].value.reg, inst.operands[1].ssaVersion}) &&
                        !BeginsDebugLocal(inst, inst.operands[0].value.reg)) {
                        const SSARef updated{inst.operands[0].value.reg, inst.operands[0].ssaVersion};
                        auto name = ResolveVariableName(inst.operands[1], false);
                        // a merge reads the update under the name of the variable it joins
                        if (const auto users = m_currentFunction->users.find(updated); users != m_currentFunction->users.end())
                            for (const auto *user : users->second)
                                if (m_livePhis.contains(user))
                                    name = ResolveVariableName(user->operands[0], false);
                        auto &overrides = m_currentFunction->ssaOverrides;
                        // the captured cell's other writes carry the name this update gives up
                        if (const auto cell = overrides.find(updated); cell != overrides.end() && m_referenceCapturedValues.contains(updated) && cell->second != name) {
                            const std::string replaced = cell->second;
                            std::vector<SSARef> holding;
                            for (const auto &[ref, other] : overrides)
                                if (ref.regIndex == updated.regIndex && other == replaced)
                                    holding.push_back(ref);
                            for (const auto &ref : holding)
                                overrides.Set(ref, name);
                        }
                        overrides.Set(updated, name);
                    }
                auto target = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(ResolveVariableName(inst.operands[0])));
                target->identifier->bHeldRegister = fillsDeclaration;
                target->identifier->bTemporary = !fillsDeclaration && IsTemporary(currentRef);
                target->identifier->bCopiedMerge =
                    !target->identifier->bTemporary && FeedsMerge(*m_currentFunction, inst.operands[0]) && KeptInLocal(currentRef);
                auto val = LiftExpression(inst.operands[0], true);
                // a single target already adjusts `...` to one value
                if (inst.operation == LiftedOperation::GETVARARGS)
                    val = Fission::MakeShared<VarArgExpression>();

                const bool isParameterWrite = inst.operands[0].value.reg < m_currentFunction->lpLiftedFunction->lpDeserialized->numparams;
                if (!isDefined && m_hoistedRegisters.contains(inst.operands[0].value.reg) &&
                    (m_referenceCaptureStarts.contains(currentRef) || m_capturedVariableWrites.contains(currentRef))) {
                    isDefined = true;
                    freshLocal = false;
                }
                if ((inst.operands[0].ssaVersion <= 1 && !isParameterWrite && !m_hoistedRegisters.contains(inst.operands[0].value.reg) &&
                     !HoldsLoopVariablePastInnerLoop(inst.operands[0].value.reg, BlockOf(&inst)) &&
                     !(isDefined && WritesOuterCell(currentRef, BlockOf(&inst)))) ||
                    (!isDefined && (freshLocal || !AssignsCapturedOrphan(inst) || UnreadNilDeclaration(&inst))) || DeclaresLocal(inst, inst.operands[0])) {
                    const auto users = m_currentFunction->users.find({inst.operands[0].value.reg, inst.operands[0].ssaVersion});
                    const bool unreadNil = inst.operation == LiftedOperation::LOAD && inst.operands.size() > 1 &&
                                           inst.operands[1].type == LiftedOperandType::ImmediateNil &&
                                           (users == m_currentFunction->users.end() ||
                                            std::ranges::all_of(users->second, [](const LiftedInstruction *user) { return user->operation == LiftedOperation::CAPTURE; }));
                    auto declaration = Fission::MakeShared<VariableDeclarationNode>(target, unreadNil ? nullptr : val);
                    declaration->declRegister = inst.operands[0].value.reg;
                    target->identifier->reg = declaration->declRegister;
                    if (const auto typed = m_currentFunction->typedLocalInitializers.find({inst.instructionIndex, inst.operands[0].value.reg});
                        typed != m_currentFunction->typedLocalInitializers.end())
                        declaration->type = Fission::MakeShared<IdentifierExpressionNode>(Fission::MakeShared<Identifier>(typed->second));
                    statements.push_back(declaration);
                } else {
                    const auto binary = NodeCast<BinaryExpressionNode>(val);
                    const auto left = binary ? NodeCast<IdentifierExpressionNode>(binary->left) : nullptr;
                    if (left && left->identifier->name == target->identifier->name && !Fission::Conditions::IsComparison(binary->op))
                        statements.push_back(Fission::MakeShared<CompoundBinaryExpressionNode>(binary->op, binary->left, binary->right));
                    else
                        statements.push_back(Fission::MakeShared<AssignmentStatementNode>(target, val));
                }
                // a constructor stays open so a block walked again (a shared state body) builds its table again
                if (forceDefinitions || inst.operation == LiftedOperation::GETVARARGS)
                    m_emission.MarkEmitted(inst.instructionIndex);
            }
            break;
        }
        }
    }
    MarkSharedWrites(statements);
    return statements;
}

// `here` is on the main line of a value written in `there`: a path that skips it only ever leaves (a guard's return), never rejoins
bool ASTLifter::OnMainLine(int32_t there, int32_t here) {
    if (there == here)
        return true;
    const auto &blocks = m_currentFunction->basicBlocks;
    if (blocks.size() > 4096)
        return false;
    // a block reached both skipping `here` and after it rejoins the line
    if (m_rejoinsOf != here) {
        m_rejoinsOf = here;
        std::vector<bool> afterHere(blocks.size(), false);
        std::vector<int32_t> stack{here};
        afterHere[here] = true;
        while (!stack.empty()) {
            const int32_t at = stack.back();
            stack.pop_back();
            for (const uint32_t next : blocks[at].successors)
                if (next < blocks.size() && !afterHere[next]) {
                    afterHere[next] = true;
                    stack.push_back(static_cast<int32_t>(next));
                }
        }
        std::vector<uint32_t> start(blocks.size() + 1, 0);
        for (const auto &block : blocks)
            for (const uint32_t next : block.successors)
                if (next < blocks.size())
                    ++start[next + 1];
        for (size_t b = 0; b < blocks.size(); ++b)
            start[b + 1] += start[b];
        std::vector<int32_t> into(start.back());
        auto fill = start;
        for (size_t b = 0; b < blocks.size(); ++b)
            for (const uint32_t next : blocks[b].successors)
                if (next < blocks.size())
                    into[fill[next]++] = static_cast<int32_t>(b);
        m_rejoins.assign(blocks.size(), false);
        for (size_t b = 0; b < blocks.size(); ++b)
            if (afterHere[b] && static_cast<int32_t>(b) != here) {
                m_rejoins[b] = true;
                stack.push_back(static_cast<int32_t>(b));
            }
        while (!stack.empty()) {
            const int32_t at = stack.back();
            stack.pop_back();
            for (uint32_t k = start[at]; k < start[at + 1]; ++k)
                if (const int32_t from = into[k]; from != here && !m_rejoins[from]) {
                    m_rejoins[from] = true;
                    stack.push_back(from);
                }
        }
    }
    return !m_rejoins[there];
}

// O1+ hands a dead, uncaptured local's register to the next single `local` of its block whose
// statement starts after the last read; a write that post-dominates every older value is that local
bool ASTLifter::FreedForNewLocal(const SSARef &value, int32_t here) {
    const auto &history = OlderValuesOf(value.regIndex);
    const size_t olderCount = static_cast<size_t>(std::ranges::lower_bound(history.versions, value.version) - history.versions.begin());
    if (olderCount == 0)
        return true;
    if (history.prefix[olderCount - 1].captured)
        return false;
    // nothing reads this store, and code laid out below still merges the older local: it is a store to that one
    const auto *written = m_currentFunction->GetDefinition({LiftedOperandType::Register, {value.regIndex}, value.version});
    if (!m_registersShuffled && written && history.prefix[olderCount - 1].lastMerge > written->instructionIndex && m_currentFunction->UseCount(value) == 0)
        return false;
    std::optional<bool> spans;
    const auto mergesAcross = [&] {
        if (!spans)
            spans = MergeSpansWrite(value.regIndex, here);
        return *spans;
    };
    const auto &nest = m_loopsOfBlock[here];
    const auto spanned =
        static_cast<size_t>(std::ranges::lower_bound(history.blocks, olderCount, {}, &std::pair<size_t, int32_t>::first) - history.blocks.begin());
    const auto older = std::ranges::subrange(history.blocks.begin(), history.blocks.begin() + static_cast<std::ptrdiff_t>(spanned));
    // one only a merge rejoins past the write; in another loop nest it was another local once something read it
    if (spanned > 0 && !m_registersShuffled) {
        const int32_t first = older.front().second;
        if (first < 0)
            return false;
        if (history.uniformBlocks < spanned || m_loopsOfBlock[first] != nest)
            return history.prefix[olderCount - 1].read && !mergesAcross();
        return (spanned == 1 && first == here) || !mergesAcross() || std::ranges::all_of(older, [&](const auto &at) { return OnMainLine(at.second, here); });
    }
    return std::ranges::all_of(older, [&](const auto &at) {
        const int32_t there = at.second;
        if (there < 0)
            return false;
        // a shuffling allocator also hands a register an outer value left dead to a local of a loop body
        const auto encloses = [&](const uint32_t loop) { return std::ranges::contains(nest, loop); };
        return (m_loopsOfBlock[there] == nest && (OnMainLine(there, here) || !mergesAcross())) ||
               (m_registersShuffled && std::ranges::all_of(m_loopsOfBlock[there], encloses) && !mergesAcross());
    });
}

// the values merges join `value` with, when all of them are written in block `here` from instruction `from` on or below it, and none
// is written to a cell already shared by reference
std::optional<boost::unordered_flat_set<int32_t>> ASTLifter::JoinedFrom(const SSARef &value, int32_t here, int32_t from) {
    boost::unordered_flat_set<int32_t> joined{value.version};
    std::vector<int32_t> pending{value.version};
    const auto join = [&](const LiftedOperand &operand) {
        if (joined.insert(operand.ssaVersion).second)
            pending.push_back(operand.ssaVersion);
    };
    while (!pending.empty()) {
        const SSARef at{value.regIndex, pending.back()};
        pending.pop_back();
        const auto *written = m_currentFunction->GetDefinition({LiftedOperandType::Register, {at.regIndex}, at.version});
        const int32_t there = written ? DefinitionBlock(written) : -1;
        if (at.version <= 0 || joined.size() > 256 || (m_referenceCapturedValues.contains(at) && !m_referenceCaptureStarts.contains(at)) ||
            !BlockDominates(here, there) || (there == here && (written->operation == LiftedOperation::PHI || written->instructionIndex < from)))
            return std::nullopt;
        if (written->operation == LiftedOperation::PHI)
            std::ranges::for_each(written->operands | std::views::drop(1), join);
        if (const auto readers = m_currentFunction->users.find(at); readers != m_currentFunction->users.end())
            for (const auto *reader : readers->second)
                if (reader->operation == LiftedOperation::PHI && m_livePhis.contains(reader))
                    join(reader->operands[0]);
    }
    return joined;
}

// whether a merge past the arms of the test block `header` ends in is a part of an expression in the register of a dead local without a value;
// what the arms write for it then assigns the declaration ahead of the test
bool ASTLifter::MergeStandsAbove(const SSARef &merged, uint32_t header) {
    const auto &debugLocals = m_currentFunction->lpLiftedFunction->lpDeserialized->locvars;
    const auto *test = m_currentFunction->basicBlocks[header].lpTail;
    if (!test || (!debugLocals.empty() && !IsTemporary(merged)))
        return false;
    const auto *reaching = ReachingDefinition(merged, static_cast<int32_t>(header));
    const auto *declaration = UnreadNilDeclaration(reaching) ? reaching : UnreadInitializer(reaching);
    const auto joined =
        declaration && StandsAbove(merged, *declaration) ? JoinedFrom(merged, static_cast<int32_t>(header), test->instructionIndex) : std::nullopt;
    if (!joined)
        return false;
    for (const int32_t version : *joined)
        m_declaredAhead.insert({merged.regIndex, version});
    return true;
}

// whether live merges join `value` with one written on a path that does not come through instruction `from` of block `here`
bool ASTLifter::JoinsValueFromElsewhere(const SSARef &value, int32_t here, int32_t from) {
    boost::unordered_flat_set<int32_t> joined{value.version};
    std::vector<int32_t> pending{value.version};
    while (!pending.empty()) {
        const SSARef at{value.regIndex, pending.back()};
        pending.pop_back();
        const auto *written = m_currentFunction->GetDefinition({LiftedOperandType::Register, {at.regIndex}, at.version});
        const int32_t there = written ? DefinitionBlock(written) : -1;
        if (there < 0 || at.version <= 0) {
            if (IsParameterRegister(at.regIndex))
                return true;
            continue;
        }
        const bool merge = written->operation == LiftedOperation::PHI;
        if (!BlockDominates(here, there) || (there == here && (merge || written->instructionIndex < from)))
            return true;
        if (merge)
            for (const auto &input : written->operands | std::views::drop(1))
                if (joined.insert(input.ssaVersion).second)
                    pending.push_back(input.ssaVersion);
        if (const auto readers = m_currentFunction->users.find(at); readers != m_currentFunction->users.end())
            for (const auto *reader : readers->second)
                if (reader->operation == LiftedOperation::PHI && m_livePhis.contains(reader) && joined.insert(reader->operands[0].ssaVersion).second)
                    pending.push_back(reader->operands[0].ssaVersion);
    }
    return false;
}

// whether the merged `value` is a local of its own that starts there, in a register a dead local freed
bool ASTLifter::MergeStartsLocal(const SSARef &value, int32_t here, int32_t from) {
    if (here < 0 || value.regIndex < m_currentFunction->lpLiftedFunction->lpDeserialized->numparams || m_hoistedRegisters.contains(value.regIndex))
        return false;
    const auto joined = JoinedFrom(value, here, from);
    // a copy of what the register held before goes back to the local that held it
    const auto returns = [&](const int32_t version) {
        const auto *at = m_currentFunction->GetDefinition({LiftedOperandType::Register, {value.regIndex}, version});
        for (int hops = 0;
             hops < 16 && at && at->operation == LiftedOperation::MOVE && at->operands.size() > 1 && at->operands[1].type == LiftedOperandType::Register;
             ++hops) {
            if (at->operands[1].value.reg == value.regIndex)
                return !joined->contains(at->operands[1].ssaVersion);
            at = m_currentFunction->GetDefinition(at->operands[1]);
        }
        return false;
    };
    return joined && FreedForNewLocal({value.regIndex, *std::ranges::min_element(*joined)}, here) && std::ranges::none_of(*joined, returns);
}

// how a write to a register reads against the register's older values: `defined` while it assigns the local they hold, `fresh`
// when it declares a new one in a dead local's register, `fills` when it fills a bare `local` declared ahead
ASTLifter::RegisterWrite ASTLifter::ClassifyRegisterWrite(const LiftedInstruction &inst) {
    if (m_splitBindings.contains({inst.operands[0].value.reg, inst.operands[0].ssaVersion}))
        return {false, true, false, false};
    // a write to a variable some closure still shares assigns it, wherever its first value was written
    if (const SSARef value{inst.operands[0].value.reg, inst.operands[0].ssaVersion};
        m_declaredAhead.contains(value) || m_capturedVariableWrites.contains(value) ||
        (m_referenceCaptureStarts.contains(value) && CellOutlivesScope(value, BlockOf(&inst))) ||
        (m_definedRegisters.contains(value.regIndex) && WritesOuterCell(value, BlockOf(&inst))))
        return {true, false, false, false};
    if (m_pinnedBindings.contains({inst.operands[0].value.reg, inst.operands[0].ssaVersion}))
        return {m_definedRegisters.contains(inst.operands[0].value.reg), false, false, false};
    auto isDefined = m_definedRegisters.contains(inst.operands[0].value.reg);
    const bool held = isDefined;
    // Without debug locals a recycled register keeps its old name. When the previous
    // value is dead and never captured, a fresh constructor is a new binding, not a
    // write to the old local: declaring it keeps `local t = {}` from becoming `t = {}`
    // and attaching the following method stores to the stale value. Any value is a new binding when
    // the old one lived in a loop (or drove a `for`) that has ended: its scope freed the register.
    const bool constructor = inst.operation == LiftedOperation::NEWTABLE || inst.operation == LiftedOperation::DUPTABLE;
    bool freshLocal = false, fillsDeclaration = false, reusesDeadLocal = false;
    if (isDefined) {
        const auto current = SSARef{inst.operands[0].value.reg, inst.operands[0].ssaVersion};
        const int32_t here = BlockOf(&inst);
        // reads the register's old value anywhere in this statement's expression; an inlined step of the same
        // expression parked in the register (`r = t[k]; r = r.f`) is the new value under construction
        const auto readsInExpression = [&](const auto &self, const LiftedInstruction *node, int depth) -> bool {
            const auto reads = [&](const LiftedOperand &operand) {
                const auto *input = m_currentFunction->GetDefinition(operand);
                const bool inlined = depth < 32 && input && input != node && input->instructionIndex < node->instructionIndex && ShouldInline(input);
                return (operand.value.reg == current.regIndex && !inlined) || (inlined && self(self, input, depth + 1));
            };
            for (size_t i = 1; i < node->operands.size(); ++i)
                if (node->operands[i].type == LiftedOperandType::Register && reads(node->operands[i]))
                    return true;
            // call arguments are implicit uses of the registers above the callee
            if ((node->operation == LiftedOperation::CALL || node->operation == LiftedOperation::CALLFB) && m_currentFunction->implicitUses.contains(node)) {
                const auto &versions = m_currentFunction->implicitUses.at(node);
                for (size_t k = 0; k < versions.size(); ++k) {
                    LiftedOperand argument = node->operands[0];
                    argument.value.reg = static_cast<uint8_t>(node->operands[0].value.reg + 1 + k);
                    argument.ssaVersion = versions[k];
                    if (reads(argument))
                        return true;
                }
            }
            return false;
        };
        // `local a = f(x); local b = a.k`: the first is dead once looked into, and the second takes its register
        const auto *earlier = inst.operands.size() > 1 && m_optimized && m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty()
                                  ? m_currentFunction->GetDefinition(inst.operands[1])
                                  : nullptr;
        const bool stepsPast = earlier && earlier->operation != LiftedOperation::PHI && inst.operands[1].value.reg == current.regIndex &&
                               LookupOver({current.regIndex, inst.operands[1].ssaVersion}) == &inst;
        const bool readsOld = !stepsPast && readsInExpression(readsInExpression, &inst, 0);
        // a parameter's register reassigns the parameter when it takes a copy of a variable (`a, b = b, a`); a computed value there can open a new local
        const int32_t parameters = m_currentFunction->lpLiftedFunction->lpDeserialized->numparams;
        // the parameter register whose value a copy carries: its entry value or a merge of it
        const auto copiedParameter = [&](const LiftedInstruction &copy) -> int32_t {
            const LiftedInstruction *at = &copy;
            for (int hops = 0; hops < 16 && at && at->operation == LiftedOperation::MOVE && at->operands.size() > 1 && at->operands[1].type == LiftedOperandType::Register; ++hops) {
                const auto &from = at->operands[1];
                if (from.ssaVersion == 0)
                    return from.value.reg < parameters ? from.value.reg : -1;
                at = m_currentFunction->GetDefinition(from);
                if (at && at->operation == LiftedOperation::PHI)
                    return from.value.reg < parameters ? from.value.reg : -1;
            }
            return -1;
        };
        // parameters trading values among themselves in one block (`a, b = b, a`) are reassigned, not redeclared
        const auto copiesVariable = [&] {
            if (copiedParameter(inst) < 0 || here < 0)
                return false;
            std::vector<int32_t> written, read;
            const auto &block = m_currentFunction->basicBlocks[here];
            for (const auto *at = block.lpHead; at && at <= block.lpTail; ++at)
                if (at->operation == LiftedOperation::MOVE && !at->operands.empty() && at->operands[0].type == LiftedOperandType::Register &&
                    at->operands[0].value.reg < parameters)
                    if (const int32_t from = copiedParameter(*at); from >= 0 && from != at->operands[0].value.reg) {
                        written.push_back(at->operands[0].value.reg);
                        read.push_back(from);
                    }
            std::ranges::sort(written);
            std::ranges::sort(read);
            written.erase(std::unique(written.begin(), written.end()), written.end());
            read.erase(std::unique(read.begin(), read.end()), read.end());
            return written.size() > 1 && written == read;
        };
        const bool shuffledReuse = m_registersShuffled && !copiesVariable();
        bool startsNewBinding = constructor || ((m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty() || IsTemporary(current)) &&
                                                ((!readsOld && (current.regIndex >= parameters || shuffledReuse)) || shuffledReuse));
        bool scopeEnded = constructor;
        const auto &history = OlderValuesOf(current.regIndex);
        const size_t olderCount = static_cast<size_t>(std::ranges::lower_bound(history.versions, current.version) - history.versions.begin());
        // a live merge of an older value with one written here or below: the paths that skip this write rejoin it as one variable
        std::optional<bool> spans;
        const auto mergesAcross = [&] {
            if (!spans)
                spans = MergeSpansWrite(current.regIndex, here);
            return *spans;
        };
        // a new local that copies a value for nobody, and takes no other, compiles to nothing: the store reassigns the variable that is there
        const bool unread = (inst.operation == LiftedOperation::MOVE || inst.operation == LiftedOperation::LOAD) && !m_registersShuffled &&
                            UnreadValue(current) && std::ranges::none_of(OlderValuesOf(current.regIndex).versions, [&](const int32_t version) {
                                const auto *later = version > current.version
                                                        ? m_currentFunction->GetDefinition({LiftedOperandType::Register, {current.regIndex}, version})
                                                        : nullptr;
                                return later && !UnreadValue({current.regIndex, version}) && BlockDominates(here, DefinitionBlock(later));
                            });
        bool reusedDeadLocal = !constructor && !unread && here >= 0 && (!readsOld || shuffledReuse) && FreedForNewLocal(current, here);
        if (startsNewBinding && olderCount > 0) {
            const auto &summary = history.prefix[olderCount - 1];
            // an older value read past this write only stays live here if a path runs from its definition to this write
            const auto olderLiveHere = [&] {
                const auto &blocks = m_currentFunction->basicBlocks;
                if (here < 0 || blocks.size() > 4096)
                    return true;
                if (shuffledReuse) {
                    // a shuffle reuses a register after its old value is dead here; a later read on a sibling arm
                    // is outside this declaration's scope and does not keep the old binding live
                    for (size_t k = 0; k < olderCount; ++k) {
                        const SSARef older{current.regIndex, history.versions[k]};
                        const auto users = m_currentFunction->users.find(older);
                        if (users == m_currentFunction->users.end())
                            continue;
                        for (const auto *user : users->second) {
                            if (user->instructionIndex <= inst.instructionIndex || (user->operation == LiftedOperation::PHI && !m_livePhis.contains(user)))
                                continue;
                            const int32_t there = user->operation == LiftedOperation::PHI ? DefinitionBlock(user) : BlockOf(user);
                            if (there == here || (there >= 0 && BlockDominates(here, there)))
                                return true;
                        }
                    }
                    return false;
                }
                for (size_t k = 0; k < olderCount; ++k) {
                    const SSARef older{current.regIndex, history.versions[k]};
                    const auto users = m_currentFunction->users.find(older);
                    if (users == m_currentFunction->users.end() ||
                        std::ranges::none_of(users->second, [&](const LiftedInstruction *user) {
                            return user->instructionIndex > inst.instructionIndex && (user->operation != LiftedOperation::PHI || m_livePhis.contains(user));
                        }))
                        continue;
                    const auto *definition = m_currentFunction->GetDefinition({LiftedOperandType::Register, {older.regIndex}, older.version});
                    const int32_t there = definition ? DefinitionBlock(definition) : -1;
                    if (there < 0)
                        return true;
                    std::vector<uint8_t> seen(blocks.size(), 0);
                    std::vector<uint32_t> pending{static_cast<uint32_t>(there)};
                    seen[there] = 1;
                    while (!pending.empty()) {
                        const uint32_t at = pending.back();
                        pending.pop_back();
                        if (static_cast<int32_t>(at) == here && at != static_cast<uint32_t>(there))
                            return true;
                        for (const uint32_t next : blocks[at].successors)
                            if (next < blocks.size() && !seen[next]) {
                                seen[next] = 1;
                                pending.push_back(next);
                            }
                    }
                    if (there == here)
                        return true;
                }
                return false;
            };
            if (summary.referenceCaptured || (summary.lastIndex > inst.instructionIndex && olderLiveHere()) || (!constructor && summary.phi && !reusedDeadLocal))
                startsNewBinding = false;
            // an older value drove a `for`, or lived in a loop that does not hold this write
            scopeEnded = scopeEnded || reusedDeadLocal || summary.forPrep;
            if (!scopeEnded && here >= 0) {
                const auto &outer = LoopsAround(here);
                for (const auto &[first, loop] : history.loops) {
                    if (first >= olderCount)
                        break;
                    if (std::ranges::find(outer, loop) == outer.end()) {
                        scopeEnded = true;
                        break;
                    }
                }
            }
        }
        if (shuffledReuse && current.regIndex < parameters && !mergesAcross()) {
            startsNewBinding = true;
            reusedDeadLocal = true;
            scopeEnded = true;
        }
        if (startsNewBinding && scopeEnded && !constructor && !shuffledReuse)
            if (const auto users = m_currentFunction->users.find(current); users != m_currentFunction->users.end())
                startsNewBinding = std::ranges::none_of(users->second, [&](const LiftedInstruction *user) {
                    if (user->operation != LiftedOperation::PHI || !m_livePhis.contains(user))
                        return false;
                    // a loop the new local enters carries it; any other merge is a branchy expression temp unless all it joins starts here
                    if (!reusedDeadLocal)
                        return true;
                    if (MergeStartsLocal(current, here, inst.instructionIndex))
                        return false;
                    const auto merge = Phis().blockOf.find(user);
                    return merge == Phis().blockOf.end() || m_loopsOfBlock[merge->second] == m_loopsOfBlock[here] ||
                           std::ranges::any_of(user->operands.begin() + 1, user->operands.end(), [&](const LiftedOperand &input) {
                               return input.type == LiftedOperandType::Register && input.ssaVersion < current.version;
                           });
                });
        // a merge joining an older value with one written here or below spans this write: the constructor
        // assigns that variable (e.g. a loop accumulator) rather than declaring a new one
        if (startsNewBinding && constructor && here >= 0 && MergeSpansWrite(current.regIndex, here))
            startsNewBinding = false;
        if (startsNewBinding && WritesOuterCell(current, here))
            startsNewBinding = false;
        // a loop body's local ends with the body: while a value of the register is read past the loop, the enclosing local holds it
        if (startsNewBinding && !shuffledReuse && here >= 0 && !history.outlived.empty() &&
            std::ranges::any_of(LoopsAround(here), [&](const uint32_t loop) { return std::ranges::contains(history.outlived, loop); }) &&
            OlderLocalEncloses(current, here))
            startsNewBinding = false;
        if ((startsNewBinding && scopeEnded) ||
            (OnlyBoundsNumericFor(inst.operands[0]) && !BeginsDebugLocal(inst, inst.operands[0].value.reg)))
            isDefined = false;
        freshLocal = reusesDeadLocal = startsNewBinding && reusedDeadLocal;
        // a write assigns an enclosing local only when one of the register's older named values is defined
        // where control always passes first; older values in sibling arms belonged to locals whose scopes closed
        if (here >= 0 && !readsOld && current.regIndex >= m_currentFunction->lpLiftedFunction->lpDeserialized->numparams &&
            m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty() && !OlderLocalEncloses(current, here)) {
            isDefined = false;
            freshLocal = true;
        }
        // a CLOSEUPVALS just ahead in this block ended the captured local's scope; the register holds a new local
        if (here >= 0 && !readsOld && m_capturedRegisters.contains(current.regIndex)) {
            const int32_t head = m_currentFunction->basicBlocks[here].lpHead->instructionIndex;
            for (auto close = ClosesFrom(head); close != m_currentFunction->lpLiftedFunction->upvalueCloses.end(); ++close) {
                const auto &[closeAt, lowest] = *close;
                if (closeAt >= inst.instructionIndex)
                    break;
                if (closeAt < head || lowest > current.regIndex)
                    continue;
                const bool liveAfter = std::ranges::any_of(m_currentFunction->users, [&](const auto &entry) {
                    return entry.first.regIndex == current.regIndex && entry.first.version < current.version &&
                           std::ranges::any_of(entry.second, [&](const LiftedInstruction *user) {
                               if (user->operation != LiftedOperation::PHI)
                                   return user->instructionIndex > closeAt;
                               const int32_t merge = DefinitionBlock(user);
                               return merge < 0 || !m_currentFunction->basicBlocks[merge].lpHead ||
                                      m_currentFunction->basicBlocks[merge].lpHead->instructionIndex > closeAt;
                           });
                });
                if (!liveAfter) {
                    isDefined = false;
                    freshLocal = true;
                }
                break;
            }
        }
        const auto *reaching = here >= 0 ? ReachingDefinition(current, here)
                                         : m_currentFunction->GetDefinition({LiftedOperandType::Register, {current.regIndex}, current.version - 1});
        // a step of the same expression parked in the register is not what was there before (`r = t; r = r.k`)
        for (int hops = 0; hops < 16 && here >= 0 && !readsOld && reaching && reaching->operation != LiftedOperation::PHI; ++hops) {
            const SSARef step{current.regIndex, reaching->operands[0].ssaVersion};
            if (reaching->operands[0].value.reg != current.regIndex || SoleUser(step) != &inst || !ShouldInline(reaching))
                break;
            reaching = ReachingDefinition(step, here);
        }
        const auto *initial = UnreadInitializer(reaching);
        // the callee's local ends with its body, a loop's with the pass
        if (initial && ((MayBeInlined(initial) && !MayBeInlined(&inst)) || !OutlivesItsLoops(initial, here)))
            initial = nullptr;
        const auto *declaration = initial ? initial : UnreadNilDeclaration(reaching) ? reaching : nullptr;
        if (declaration && !readsOld && (m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty() || IsTemporary(current)) &&
            StandsAbove(current, *declaration)) {
            isDefined = false;
            freshLocal = true;
        }
        // the compiler makes an empty table larger, for what is stored in it later, only where it declares a local
        else if (
            reaching && startsNewBinding && inst.operation == LiftedOperation::NEWTABLE && !m_registersShuffled &&
            m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty() && (inst.operands[1].value.imm.n > 0 || inst.operands[2].value.imm.n > 0) &&
            [&] {
                const auto plan = PlanTableLiteral(inst, false);
                return plan && plan->stores.empty();
            }()
        ) {
            isDefined = false;
            freshLocal = true;
        }
        // the bare `local` an unread nil load declared is the variable this write fills
        else if ((UnreadNilDeclaration(reaching) && OutlivesItsLoops(reaching, here)) || UnreadNilDeclaration(initial)) {
            isDefined = true;
            freshLocal = false;
            fillsDeclaration = true;
        } else if (initial && !readsOld) {
            // a constant local nothing reads or writes compiles to nothing: the store the bytecode kept is one this write reassigns
            isDefined = true;
            freshLocal = false;
        } else if (
            reaching && !readsOld && !(m_optimized && unread) &&
            (m_currentFunction->UseCount(current) == 0 || !SoleUser(current) || SoleUser(current)->operation != LiftedOperation::MOVE) &&
            (m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty() || !WritesDebugLocal(&inst)) &&
            current.regIndex >= m_currentFunction->lpLiftedFunction->lpDeserialized->numparams &&
            (((BlockOf(reaching) == here || UnreadValue(current)) && ShouldInline(reaching)) || TakenFromTop(reaching, current))
        ) {
            // the register held an expression temporary earlier in this block, so no enclosing local owns it: a write not merely copied on declares one,
            // unless a merge this block does not dominate joins it, or a later write, with the local's other values (a loop-carried local parked a temporary)
            const auto users = m_currentFunction->users.find({reaching->operands[0].value.reg, reaching->operands[0].ssaVersion});
            const auto readers = m_currentFunction->users.find(current);
            const bool joined = (!m_registersShuffled && MergeSpansWrite(current.regIndex, here)) ||
                                (readers != m_currentFunction->users.end() && std::ranges::any_of(readers->second, [&](const LiftedInstruction *user) {
                                     return m_livePhis.contains(user) && (DefinitionBlock(user) < 0 || !BlockDominates(here, DefinitionBlock(user)));
                                 }));
            if (!joined && (users == m_currentFunction->users.end() ||
                std::ranges::all_of(users->second, [&](const LiftedInstruction *user) { return user->instructionIndex < inst.instructionIndex; }))) {
                isDefined = false;
                freshLocal = true;
            }
        }
    }
    if (held && !isDefined && JoinsValueFromElsewhere({inst.operands[0].value.reg, inst.operands[0].ssaVersion}, BlockOf(&inst), inst.instructionIndex)) {
        isDefined = true;
        freshLocal = false;
    }
    return {isDefined, freshLocal, fillsDeclaration, freshLocal && reusesDeadLocal};
}

bool ASTLifter::UnreadValue(const SSARef &value) const {
    const auto readers = m_currentFunction->users.find(value);
    return readers == m_currentFunction->users.end() || std::ranges::all_of(readers->second, [&](const LiftedInstruction *user) {
               return user->operation == LiftedOperation::PHI && !m_livePhis.contains(user);
           });
}

// a call, a list or a join takes its operands from the top of the stack, where no local is, and so does what computes one of them there
bool ASTLifter::OperandFromTop(const SSARef &value) const {
    std::vector<SSARef> pending{value};
    boost::unordered_flat_set<SSARef, std::hash<SSARef>> seen{value};
    while (!pending.empty() && seen.size() < 32) {
        const SSARef at = pending.back();
        pending.pop_back();
        const auto readers = m_currentFunction->users.find(at);
        if (readers == m_currentFunction->users.end())
            continue;
        for (const LiftedInstruction *user : readers->second) {
            const auto operation = user->operation;
            if (operation == LiftedOperation::CALL || operation == LiftedOperation::CALLFB || operation == LiftedOperation::CONCAT ||
                (operation == LiftedOperation::SETLIST && user->operands[0].value.reg != at.regIndex))
                return true;
            if (user->operands.empty() || user->operands[0].type != LiftedOperandType::Register)
                continue;
            const SSARef made{user->operands[0].value.reg, user->operands[0].ssaVersion};
            const bool passes = operation == LiftedOperation::PHI ? m_livePhis.contains(user)
                                                                  : made.regIndex <= at.regIndex && m_currentFunction->GetDefinition(user->operands[0]) == user;
            if (passes && seen.insert(made).second)
                pending.push_back(made);
        }
    }
    return false;
}

// whether a table is made for one place outside the frame, which is all that reads it but the stores that fill it
bool ASTLifter::MadeForOneStore(const LiftedInstruction &made, const SSARef &value) const {
    const auto readers = m_currentFunction->users.find(value);
    if ((made.operation != LiftedOperation::NEWTABLE && made.operation != LiftedOperation::DUPTABLE) || readers == m_currentFunction->users.end())
        return false;
    const auto holds = [&](const LiftedOperand &operand) {
        return operand.type == LiftedOperandType::Register && operand.value.reg == value.regIndex && operand.ssaVersion == value.version;
    };
    int stores = 0;
    for (const LiftedInstruction *user : readers->second)
        switch (user->operation) {
        case LiftedOperation::SETLIST:
            if (!holds(user->operands[0]))
                return false;
            break;
        case LiftedOperation::SETTABLE:
        case LiftedOperation::SETTABLEKS:
        case LiftedOperation::SETTABLEN:
        case LiftedOperation::SETGLOBAL:
        case LiftedOperation::SETUPVAL:
            stores += holds(user->operands[0]);
            break;
        default:
            return false;
        }
    return stores == 1;
}

// `value`, or each value a dead merge joins but `written`, was such an operand, is a table made for one store, or is a function or a result of
// a call nothing reads: the register belongs to no older local
bool ASTLifter::TakenFromTop(const LiftedInstruction *value, const SSARef &written) {
    if (m_registersShuffled)
        return false;
    std::vector<const LiftedInstruction *> pending{value};
    boost::unordered_flat_set<const LiftedInstruction *> seen{value};
    while (!pending.empty()) {
        const auto *at = pending.back();
        pending.pop_back();
        if (!at || seen.size() > 32)
            return false;
        if (at->operation == LiftedOperation::PHI && !m_livePhis.contains(at)) {
            for (const auto &input : at->operands | std::views::drop(1))
                if (input.ssaVersion != written.version)
                    if (const auto *joined = m_currentFunction->GetDefinition(input); !joined || seen.insert(joined).second)
                        pending.push_back(joined);
            continue;
        }
        const auto outputs = m_defsByInstruction.find(at);
        const bool called = outputs != m_defsByInstruction.end() && outputs->second.size() > 1;
        const SSARef ref{written.regIndex, at->operation == LiftedOperation::PHI || outputs == m_defsByInstruction.end() ? at->operands[0].ssaVersion : [&] {
                             const auto result = std::ranges::find(outputs->second, written.regIndex, &SSARef::regIndex);
                             return result == outputs->second.end() ? -1 : result->version;
                         }()};
        const bool function = at->operation == LiftedOperation::NEWCLOSURE || at->operation == LiftedOperation::DUPCLOSURE;
        const bool named = m_currentFunction->lpLiftedFunction->lpDeserialized->locvars.empty() || !IsTemporary(ref);
        if (named && !OperandFromTop(ref) && !((called || function) && UnreadValue(ref)) && !MadeForOneStore(*at, ref))
            return false;
    }
    return true;
}

bool ASTLifter::CanReach(uint32_t start, uint32_t target, uint32_t stopBlock, const boost::unordered_flat_set<uint32_t> &visitedScopes) {
    if (start == target)
        return true;
    // The forward search never expands the start when it is the stop, and never pushes a
    // scoped target; mirror both so the reversed search cannot "find" either barrier itself.
    if (start == stopBlock || visitedScopes.contains(target))
        return false;

    const auto &blocks = m_currentFunction->basicBlocks;
    if (start >= blocks.size() || target >= blocks.size())
        return false;

    // a path down to the target takes some edge from above it to it or below
    if (m_cfBackCoverBlocks != blocks.data() || m_cfBackCover.size() != blocks.size() + 1) {
        m_cfBackCoverBlocks = blocks.data();
        m_cfBackCover.assign(blocks.size() + 1, 0);
        for (const auto &block : blocks)
            for (const uint32_t succ : block.successors)
                if (succ < block.dwBlockId && block.dwBlockId < blocks.size()) {
                    ++m_cfBackCover[succ];
                    --m_cfBackCover[block.dwBlockId];
                }
        for (size_t at = 1; at < m_cfBackCover.size(); ++at)
            m_cfBackCover[at] += m_cfBackCover[at - 1];
    }
    if (start > target && m_cfBackCover[target] == 0)
        return false;

    // When the stop dominates the target (a loop header above its latch, queried for every
    // while header), search backward from the target: the barrier cuts the region to the loop
    // body, while forward search scans everything downstream per loop. Reversal
    // keeps the answer: the same edges are skipped (a latch's back-edge either way) and the
    // same barriers apply.
    const bool reverse = stopBlock < blocks.size() && stopBlock != target &&
                         BlockDominates(static_cast<int32_t>(stopBlock), static_cast<int32_t>(target));

    if (m_cfReachMarks.size() < blocks.size())
        m_cfReachMarks.resize(blocks.size(), 0);
    if (++m_cfReachStamp == 0) {
        std::ranges::fill(m_cfReachMarks, 0);
        m_cfReachStamp = 1;
    }
    const uint32_t stamp = m_cfReachStamp;
    // marks `id` visited; false when it already was
    const auto visit = [&](uint32_t id) {
        if (m_cfReachMarks[id] == stamp)
            return false;
        m_cfReachMarks[id] = stamp;
        return true;
    };

    if (reverse) {
        std::vector<uint32_t> pending{target};
        while (!pending.empty()) {
            const uint32_t curr = pending.back();
            pending.pop_back();
            if (curr == start)
                return true;
            if (curr == stopBlock || curr >= blocks.size())
                continue;
            if (!visit(curr))
                continue;
            for (const uint32_t prev : blocks[curr].predecessors) {
                if (prev >= blocks.size())
                    continue;
                if (blocks[prev].bType == BlockType::LoopLatch && curr < prev)
                    continue;
                if (visitedScopes.contains(prev))
                    continue;
                pending.push_back(prev);
            }
        }
        return false;
    }

    std::queue<uint32_t> q;

    q.push(start);
    visit(start);

    while (!q.empty()) {
        uint32_t curr = q.front();
        q.pop();

        if (curr == target)
            return true;
        if (curr == stopBlock)
            continue;

        const auto &block = m_currentFunction->basicBlocks[curr];

        for (uint32_t succ : block.successors) {
            if (block.bType == BlockType::LoopLatch && succ < curr)
                continue;

            if (visitedScopes.contains(succ))
                continue;

            if (visit(succ))
                q.push(succ);
        }
    }
    return false;
}

std::string ASTLifter::ResolveVariableName(const LiftedOperand &op, bool markDefined) {
    if (op.type != LiftedOperandType::Register)
        return "err_not_reg";

    // read-site resolutions pass false: naming a use is not a declaration, and marking it
    // "defined" made the next write to the slot a bare assignment (global leak) instead of a local
    if (markDefined)
        m_definedRegisters.insert(op.value.reg);
    std::string name = m_currentFunction->GetVarName(op.value.reg, op.ssaVersion);
    if (name.empty())
        return std::format("v{}", op.value.reg);

    return name;
}

void ASTLifter::SeedEnclosingNames(AnalyzedFunction &target) {
    auto &added = m_enclosingScratch;
    size_t count = 0;
    const auto add = [&](const auto &name) {
        if (count == added.size())
            added.emplace_back();
        added[count++] = name;
    };
    for (const auto &[_, name] : m_currentFunction->upvalueNames)
        add(name);
    for (const auto &[_, name] : m_currentFunction->upvalueNameOverrides)
        add(name);
    for (const int32_t reg : m_definedRegisters) {
        if (const auto it = m_currentFunction->receiverNameOverrides.find(static_cast<uint8_t>(reg)); it != m_currentFunction->receiverNameOverrides.end())
            add(it->second);
        else if (const auto it = m_currentFunction->globalRegNames.find(reg); it != m_currentFunction->globalRegNames.end())
            add(it->second);
        else
            add(std::format("v{}", reg));
    }
    added.resize(count);

    auto &seed = m_enclosingSeed;
    const auto &enclosing = m_currentFunction->enclosingNames;
    if (!seed.outer || !(seed.from == enclosing)) {
        seed.from = enclosing;
        seed.outer = enclosing.names || enclosing.versions || enclosing.overrides || enclosing.outer
                         ? std::make_shared<const AnalyzedFunction::SharedNames>(enclosing)
                         : std::make_shared<const AnalyzedFunction::SharedNames>();
    }
    if (!seed.names || seed.added != added) {
        seed.names = std::make_shared<const boost::unordered_flat_set<std::string>>(added.begin(), added.end());
        seed.added = added;
    }
    target.enclosingNames.names = seed.names;
    target.enclosingNames.outer = seed.outer->names || seed.outer->versions || seed.outer->overrides || seed.outer->outer ? seed.outer : nullptr;
    target.enclosingNames.versions = m_currentFunction->variableNameIndex;
    target.enclosingNames.defined.reset();
    for (const int32_t reg : m_definedRegisters)
        if (reg >= 0 && reg < 256)
            target.enclosingNames.defined.set(reg);
    target.enclosingNames.limit = m_currentFunction->variableNameIndex ? m_currentFunction->variableNameIndex->stamp : 0;
    target.enclosingNames.overrides = m_currentFunction->ssaOverrides.Index();
    target.enclosingNames.overridesLimit = target.enclosingNames.overrides ? target.enclosingNames.overrides->stamp : 0;
}
