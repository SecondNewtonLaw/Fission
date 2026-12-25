//
// Created by Dottik on 1/10/2026.
//

#pragma once
#include "BytecodeLifter.hpp"
#include "ControlFlowAnalyzer.hpp"
#include "Deserializer.hpp"
#include "InstructionDecoder.hpp"

#include <memory>
#include <unordered_map>
#include <vector>

// Luau's builtin metadata (Compiler/src/Builtins.h is internal); the layout mirrors Luau's and resolves against Luau.Compiler.
namespace Luau::Compile {
    struct BuiltinInfo {
        int params;
        int results;
        unsigned int flags;
    };
    BuiltinInfo getBuiltinInfo(int bfid);
} // namespace Luau::Compile

// Source line spans of every function in a chunk; an instruction whose line falls in another function's span is that function's body inlined
// by the compiler at O2. Needs line info (debug level 1+).
struct InlineSourceMap {
    struct Source {
        const DeserializedFunction *function;
        int32_t parent;
        int32_t firstLine;
        int32_t lastLine;
        // the body sits on its header's line, which the parent spends creating it at these pcs
        bool oneLine = false;
        int32_t headerFirst = -1, headerLast = -1;
    };
    std::vector<Source> sources;
    // per source line: the innermost inlinable function whose body spans it, or -1
    std::vector<int32_t> innermostByLine;
    bool hasLineInfo = false;
    // a single-result builtin call left multret: only below O2, where every call in a spreading slot spreads
    bool singleResultBuiltinsSpread = false;
    // an import or a constant-operand opcode: compiled at O1+, where `x or K` is ORK rather than a test and a load
    bool constantOperands = false;
    std::unordered_map<const DeserializedFunction *, const LiftedFunction *> lifted;
    // upvalue counts as compiled: recovery appends captures past them
    std::unordered_map<const DeserializedFunction *, uint8_t> upvalues;
};

std::shared_ptr<const InlineSourceMap> BuildInlineSourceMap(const DeserializedBytecode &bytecode, Fission::InstructionDecoder *decoder, const LiftedFunction &root);

// Fills LiftedFunction::inlineOrigin for the whole tree.
void AssignInlineOrigins(LiftedFunction &root, const InlineSourceMap &map);

// Sets LiftedFunction::inlinedElsewhere on every function some inlineOrigin in the tree names, or on all where no lines could name one.
void MarkInlinedCallees(LiftedFunction &root, const InlineSourceMap &map);

// Puts into inlined bodies the constants of tables only ever read, which the function itself was compiled with; `RestoreTableReads` puts the
// reads left back, and is true where that brought jumps back, after which CFA and SSA must be rebuilt.
void FoldTableFields(LiftedFunction &root, const InlineSourceMap &map);
bool RestoreTableReads(LiftedFunction &root);

// Rewrites each inlined body proven to do what its callee does into a call of the callee's closure. True when an instruction stream changed, after
// which the tree's CFA and SSA must be rebuilt. With `apart`, no call goes back into a function some creator shares another's copy of.
bool RecoverInlinedCalls(AnalyzedFunction &root, const InlineSourceMap &map, bool apart = false);

// Whether a function is created somewhere without a value its lifted copy reads: a call was put back into a copy others share.
bool LacksCapture(const LiftedFunction &root, const InlineSourceMap &map);
