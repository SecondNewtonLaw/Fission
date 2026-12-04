# Decompiler pipeline audit

Top-down review of the lifting pipeline (`Deserializer -> BytecodeLifter ->
ControlFlowAnalyzer -> SSABuilder -> ASTLifter -> AST rewriters ->
SourceGenerator`) against the 166-case RealLuauBenchmark corpus and Fission's own
integration suite. The goal was to find structural causes rather than
case-specific surfaces: places where one stage hands the next a graph, an SSA
version or a name that is already wrong.

Measurements use the benchmark's Fission server adapter with `mode: "vanilla"`,
one run per case, unless stated otherwise. `Score` is the benchmark's composite;
`correctness` is its bytecode/source similarity component.

## Pipeline as found

1. `Deserializer` reads protos/constants/debug info with bounds checks, but a
   string constant with an out-of-range id silently became `""`, and a proto may
   list itself as a child.
2. `BytecodeLifter` lifts 1:1 to `LiftedOperation` and validates jump targets,
   but trusted constant/upvalue/global/import operands and treated register
   index `maxstacksize` as valid everywhere.
3. `ControlFlowAnalyzer::DetermineBasicBlocks` partitions leaders, then
   `OptimizeGraph` folds boolean values, converges copied returns and removes
   empty forwarders. `PruneUnreachable` and `IdentifyStructures` follow.
4. `SSABuilder` renames under the dominator stack. Phis are inserted from
   dominance frontiers, so loop-carried values depend on the loop being
   recognised as a natural loop.
5. `ASTLifter` structures block ranges. It can duplicate a shared tail, fold a
   single-entry boolean region into one formula (`DetectGuardRegion`), and
   recover inlined bodies (`RecoverInline`).
6. ~30 AST rewriters run in a fixed order. `IfExpressionFolder` folds branch
   assignments into if-expressions.
7. `SourceGenerator` renders names and literals.

## Findings

### Fixed in this audit

| # | Finding | Evidence | Fix |
| --- | --- | --- | --- |
| 1 | Invalid input was reported as an internal failure: `DecompilerError` was caught as `FailedToDecompile` with no message, so the server could only answer HTTP 500. | 10 corpus cases returned `http-500`; `probe_server.py` showed an empty error body. | The safety boundary classifies `DecompilerError` as `FailedToDeserialize`, preserves `what()`, and the server answers 422. |
| 2 | A proto that lists itself as a child hung the decompiler before the AST layer. `BuildInlineSourceMap` recorded the proto as its own parent and `AssignInlineOrigins` followed `parent` forever. | `closures-cyclic-child-proto` timed out in Batch/server. | Reject a self-parent and bound both ancestor walks. Now fails in ~1 ms. |
| 3 | Debug names were used as identifiers verbatim. A keyword or a space produced unparsable source (`local function end end(while)`). | `closures-keyword-debug-names` was `parse-error`; `real-fengine-invalid-debug-names` emitted identifiers with spaces. | Shared `LuauIdentifiers` predicate/sanitizer; only the classic Lua keywords are reserved (Luau's `continue`/`type`/`export` are legal identifiers). |
| 4 | Untrusted operand references were not validated: LOADK constant index, GETUPVAL/SETUPVAL index, GETGLOBAL/SETGLOBAL name, GETIMPORT path, string constant ids, SETLIST frame start. | Hostile blobs either produced invented bindings (`uv_255`), silently dropped data, or escaped as `std::out_of_range` (HTTP 500). | Reject at the lifter with `DecompilerError`. A stale read at register `maxstacksize` stays accepted: the VM tolerates it and the benchmark models it as a legal roundtrip. |
| 5 | `OptimizeIR` was a single `while (ConstantPropagation.Changed())` with no bound and ran after `RecoverInline`; folding destroyed the line-table evidence recovery needs. | RecoverInline regressions when the pass ran first. | Recovery runs first, then fold -> repartition -> `OptimizeGraph` -> `PruneUnreachable` -> `IdentifyStructures` -> SSA, bounded to 16 rounds. |
| 6 | Constant propagation trusted SSA versions of loop-carried registers. On a shuffled layout where the body block precedes the FORNLOOP latch, the SSA builder can miss the body phi and bind a use to the pre-loop value; the pass folded `i % 2 == 0` at `i == 1` and deleted the body. | `shuffled_shortcircuit_and.luauc` lost the `then` arm with `--optimize-ir`. | Registers written implicitly by FORNLOOP/FORGLOOP are overdefined, so a layout cannot make a loop-carried value look constant. |
| 7 | `IfExpressionFolder::SameOperand` only compared identifiers, so `c and x or function() ... end` kept two copies of the fallback closure (one extra prototype). | cobalt/quartz output had duplicated closure literals; recompiled cobalt had 37 protos vs the source's 35. | Equal closure literals compare by rendered source; the existing rewrite now fires. |
| 8 | A multi-term boolean guard lowered to nested if-expressions was kept as a ternary tree instead of `and`/`or`. | `control-flow-logical-branching` correctness 0.497; the condition expanded into repeated ternaries. | Truthiness-context if-expressions with boolean arms fold to operators, and repeated suffixes factor (`if C then R else (Y and R)` == `(C or Y) and R`). Same-literal arms stay an if-expression because the test can throw. |
| 9 | Newly added hostile cases reached unchecked DUPCLOSURE/DUPTABLE/field-name/CLOSEUPVALS/NEWCLOSURE-capture/CAPTURE operands. | Cases returned HTTP 500 or decompiled illegal input. | Validate the constant kind/range, the frame register, CAPTURE's mode/index, and that captures match the child's `nups`; all become clean 422 rejections. |
| 10 | A control-flow target inside a multi-word instruction's AUX slot was lifted as an instruction boundary. | `control-flow-jump-into-aux` was accepted. | Record AUX slots before decoding and reject any jump target in one. |

### Open structural issues

- **Natural-loop detection and shuffled FORN layouts.** `IdentifyStructures`
  rejects a backward edge when its target does not dominate the latch. Some
  shuffled numeric-for bodies put the loop latch (FORNLOOP) before the body and
  the backward jump inside the body, so the loop is not recognised. The AST
  lifter recovers it from the FORN opcodes, but SSA is incomplete (missing
  phis), which is the root cause behind finding 6. The overdefined guard makes
  constant propagation safe; it does not repair the SSA graph.
- **Boolean-region flattening.** `DetectGuardRegion` turns a nested
  `if c then if c then ... end end` chain into one `if c ~= 0 or c ~= 0 ... then
  return end`. The output is semantically equivalent and bytecode-similar, but
  the repeated terms are not source structure. Distinguishing a statement
  nesting from a materialised short-circuit value region would fix it.
- **Duplicated tails.** `ASTLifter` clones a shared continuation when the CFG is
  irreducible or a merge is lost to a shuffle. This is the remaining source of
  repeated statements and extra instructions beyond the source.
- **CP/RecoverInline ordering.** Recovery now runs before folding, but a later
  fold can still replace a recovered call with its value. If both features are
  requested, the recovered-call presentation is not stable yet.
- **Method / call-window reconstruction.** `namecall-fixed-args` still resolves
  the receiver from the wrong register window (`produce():method(produce())`
  instead of `object:method(produce())`), and dot-defined constructors are still
  turned into colon methods in some game cases.
- **Top-level declaration hoisting.** `DeclarationHoister`/`ScopeBlockIntroducer`
  can split one source local into an outer uninitialized declaration and an
  inner `do`-scoped shadow (seen in
  `real-scriptssrc-wake-up-beast-mode`), changing local lifetimes and therefore
  the recompiled bytecode.
- **Obfuscated VM cases** (`vm-*`, `real-zoop-rat-vm`) are still dominated by
  execution/behavior failures, which is a separate VM-semantics problem rather
  than CFA.

## Measurements

Robustness subset (19 red-team cases), server:

| State | Sum of case totals |
| --- | ---: |
| Before | 2.1 |
| After  | 16.2 |

Ten HTTP-500 cases became clean rejections (0.05 -> 1.0 each), five
accepted-illegal cases became rejections (0.2 -> 1.0), and
`closures-keyword-debug-names` went from `parse-error` (0.2) to `ok` (1.0).
`illegal-setlist-lifetime` and `pcall-oob-constant-index` now reject.

Full corpus, server, `OptimizeIR` off. Before is the session's `b03c8258`
(pre-audit); after is this work:

| Category | Before | After |
| --- | ---: | ---: |
| `normal` (115) | 0.7181 | 0.7208 |
| `obfuscated` (17) | 0.8079 | 0.8216 |
| `red_team` (65) | 0.6704 | 0.9181 |
| **Composite (equal category mean)** | **0.7321** | **0.8202** |

The pre-audit server crashed while processing
`red_team/closures-cyclic-child-proto`, so a single full run cannot finish on it
(0.6649 red-team partial, composite 0.7303). The 0.6704 red-team figure was
obtained by restarting the old server and running the remaining cases; it is the
most favourable number for the old code, so the composite gain is at least
+0.088.

The corpus was extended repeatedly during the audit (197 -> 212 cases). Current
corpus, server:

| Category | Score |
| --- | ---: |
| `normal` (118) | 0.7248 |
| `obfuscated` (17) | 0.8216 |
| `red_team` (82) | 0.9350 |
| **Composite** | **0.8272** |

Safety is 1.000: no HTTP 500, no accepted-illegal input, no unparsable source,
and no crash across the 212 cases. The only deliberately rejected roundtrip case
is `real-fengine-invalid-debug-names` (0.2), whose shared string table makes its
debug-name corruption indistinguishable from an invalid import path.

Per-case gains from the condition and closure rewrites:

| Case | Before | After |
| --- | ---: | ---: |
| `normal/real-cobalt-incoming-interceptor` | 0.222 correctness | 0.458 |
| `normal/real-quartz-framework` | 0.222 | 0.502 |
| `normal/control-flow-logical-branching` | 0.497 | 0.787 |

`OptimizeIR` on reruns the fixpoint pipeline and folds dispatch-style chains
(e.g. `local result = 16; if sel == 0 then result = advance(result, 0) ...`
becomes an if-expression of `advance(16, k)` calls), but did not move the corpus
composite on its own when the loop-soundness guard was in place, so it remains
opt-in.

## Verification

- `Fission.Tests`: 832 cases, 830 passed, 2 skipped, 52,484 assertions
  (includes a new `OptimizeIR` shuffled-loop regression).
- `Samples/StressTests/run_all.ps1`: 23/23.
- Robustness probe and corpus runs were made against a freshly linked
  `Fission.Server.exe`.

### Build note

CMake enables reproducible builds (`CATCH_ENABLE_REPRODUCIBLE_BUILD`), so a
static library and dependent exe can keep the same timestamp. MSBuild may then
skip relinking an exe whose only dependency changed in `Fission.Decompiler`.
When measuring, delete `cmake-build-work/Release/Fission.Server.exe` (and
`Fission.CLI.exe` / `Fission.Tests.exe` when relevant) before building; otherwise
the old binary is measured.
