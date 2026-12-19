# Decompiler Performance Optimization Plan

Baseline measured 2026-12-19 on the release CLI build with representative large inputs compiled at O2 debug 1. The goal is to reduce decompilation latency without changing decompiled behavior, source output on unaffected paths, or existing API compatibility.

## Measured baseline

| Input | Total decompile | AST lift | CFA | SSA | AST rewrite | Source gen | Other |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `scale-closure-loop-captures` | 24.44 s | 0.10 s | 0.015 s | 0.004 s | 24.30 s | 0.003 s | ~0.02 s |
| `scale-cfa-early-returns` | 4.41 s | 0.77 s | 0.57 s | 0.037 s | 2.38 s | 0.035 s | ~0.62 s |
| `scale-cfa-dispatch-linear` | 2.88 s | 0.95 s | 0.51 s | 0.023 s | 1.30 s | 0.016 s | ~0.08 s |
| `scale-cfa-deep-nesting` | 0.79 s | 0.20 s | 0.060 s | 0.019 s | 0.36 s | 0.019 s | ~0.14 s |

Rewriter stage split for the same inputs:

| Input | Structure | Value folding | Scoping | Final naming |
| --- | ---: | ---: | ---: | ---: |
| `scale-closure-loop-captures` | 0.027 s | 7.70 s | 16.57 s | 0.005 s |
| `scale-cfa-early-returns` | 0.29 s | 1.59 s | 0.47 s | 0.44 s |
| `scale-cfa-dispatch-linear` | 0.16 s | 0.92 s | 0.21 s | 0.036 s |
| `scale-cfa-deep-nesting` | 0.10 s | 0.11 s | 0.14 s | 0.076 s |

Targeted disable experiments:

- `scale-closure-loop-captures`: disabling `Known Loop Cleaner`, `Known Loop Cleaner 2`, and `Known Loop Cleaner 3` drops AST rewriting from 21.52 s to 0.065 s and total time from 21.7 s to 0.255 s. The three cleaner passes account for nearly all of the 7.0 s value-folding cost and 14.4 s scoping cost on this shape.
- `scale-cfa-early-returns`:
  - Disabling `Dead Arm Pruner` drops AST rewriting from about 2.2 s to 1.28 s.
  - Disabling `Parameter Alias Eliminator` drops final naming from about 0.44 s to 0.086 s.
  - Disabling `Loop Reroller` drops scoping from about 0.46 s to 0.33 s.
  - Disabling `Const Literal Folder`, folding folders, scope flattening, declaration sinking, or table rebuilding individually changes runtime by smaller amounts or noise.
- `scale-cfa-dispatch-linear` and `scale-cfa-early-returns`: disabling the loop cleaner does not materially reduce time, so the main costs there are other value-folding passes, AST lifting, CFA, and final naming.

## Phase 0: preserve baseline and keep regression cost zero

Completed with the red-team parse fix:

- `LongConditionSplitter` turns oversized `and`/`or` conditions into flat short-circuit guards, fixing `nested-if-8000` output parsing without changing evaluation order.
- Name collection for the splitter is lazy and only runs when a condition actually exceeds the split threshold, so ordinary inputs pay only the per-statement condition check.

Add observation without behavior change:

- Extend timing breakdown to optionally report each individual rewriter pass, not just stage totals, behind the existing timing flag/API.
- Record medians over repeated runs for the baseline table above so subsequent changes can be compared reliably.

## Phase 1: KnownLoopCleaner fast path (highest priority)

Problem sites: `KnownLoopCleaner.hpp:130` (`Run`), `KnownLoopCleaner.hpp:1948` (`ComputeLiveAfter`), `KnownLoopCleaner.hpp:3723` (`TryRemoveLoop`).

Observed issue:

- `TryRemoveLoop` calls `ComputeLiveAfter(statement.get())` for each candidate loop before it knows whether the loop writes an outer binding that needs liveness information.
- `ComputeLiveAfter` recomputes `MaxLoopNesting` over the whole function, calls `CollectReadBindings(nullptr)` over the whole function, and performs a fresh full-function backward liveness traversal with `unordered_set` sets for every candidate.
- The pass runs up to three times per decompilation with separate instances.

Planned changes, in order:

1. Reorder `TryRemoveLoop` analysis: collect loop writes and local declarations first; resolve outer writes and reject unsupported outer/global writes before computing liveness. If the loop only writes its own locals, skip liveness entirely.
2. Memoize liveness per function-root state:
   - Compute max loop nesting once per run.
   - Cache the fallback read set once per run.
   - Reuse live-after sets across candidate loops while the AST is unchanged; invalidate only on an actual loop/statement rewrite.
   - Prefer collecting live-after for all candidate loops in one backward traversal over the function instead of one full traversal per loop.
3. Reduce liveness allocation overhead:
   - Replace per-statement `unordered_set<const void*>` copies with a compact binding-index bitset or reusable flat sets.
   - Keep binding IDs stable while a run is in progress.
4. Run the cleaner's second and third pipeline calls only when the prior call actually changed the AST or new candidate loops were exposed; skip the pass entirely when no candidate loop shape exists.
5. Keep the existing 3,000-statement scale guard and adaptive deep-nesting fallback intact.

Acceptance:

- `scale-closure-loop-captures` decompile time below 2 s and AST rewrite below 1 s.
- Known-loop cleaner disabled output comparison stays byte-identical on cases where the cleaner made no change.
- All loop, closure, state-machine, and replay regressions remain green.
- No increase in timeouts on nested-loop/deep nesting inputs.

### Phase 1 result (implemented 2026-12-19)

- Reordered `TryRemoveLoop` to collect writes, local declarations, and outer write slots before any liveness query. Loops with only local writes now skip liveness entirely.
- Replaced per-loop full-function `ComputeLiveAfter` scans with one batch backward liveness pass per function-root state. Live-after sets are collected for all loop candidates in that pass, keyed by the current function root, and invalidated at every AST rewrite site.
- `scale-closure-loop-captures` decompilation dropped from 24.44 s (AST rewriting 24.30 s, value folding 7.70 s, scoping 16.57 s) to 0.362 s decompilation (AST rewriting 0.220 s, value folding 0.072 s, scoping 0.122 s) in the clean measurement. Output SHA-256 remained `A3F90F88396FD3F60A80D7B63985366EA8EF9C8E171AFF0D704870C03436D2EF`.
- Repeated runs under temporary host CPU contention measured 0.93-1.09 s decompilation, still over 20x faster, with identical output.
- `scale-cfa-dispatch-linear` alternating KLC on/off check: 2.96 s on versus 2.75 s off in the clean round, matching the prior baseline within noise; output remained identical.
- Verification: full suite 1365/1365 passed, and all 23 stress samples passed.

## Phase 2: DeadArmPruner and value-folding passes

Problem sites: `DeadArmPruner.hpp:43` (`Run`), `DeadArmPruner.hpp:565` (`Simulate`), `DeadArmPruner.hpp:4131` (`WalkBlock`), and repeated folder passes in `Decompiler.cpp`.

Observed issue:

- On `scale-cfa-early-returns`, disabling `Dead Arm Pruner` saves roughly 1 s of AST rewriting.
- The pruner repeatedly simulates statement slices with scope/environment maps and walks large statements for facts/mentions.

Planned changes:

1. Use the new per-pass timings to split the remaining value-folding cost between `Dead Arm Pruner`, `Const Literal Folder`, and the if/and/guarded folders before changing code.
2. Cache immutable statement facts and mention sets per AST generation; invalidate on rewrite instead of recomputing during every arm check.
3. Add cheap early-outs in `WalkBlock` / `Simulate` for statements with no literal, table, local, or control test that the pruner can decide.
4. Avoid copying full `Env` maps into simulation attempts when only a small local scope changes; use scoped overlay/rollback or copy-on-write environments.
5. Combine adjacent folds only where equivalence is already covered by existing tests, starting with repeated `Const Literal Folder` / dead-local cleanup passes if timings justify it.

Acceptance:

- `scale-cfa-early-returns` AST rewrite below 1.2 s and total decompile below 2.5 s.
- No behavior, parse, or output regressions in dead-arm, state-machine, OOP, or type tests.

### Phase 2 result (implemented 2026-12-19)

- Profiling `DeadArmPruner::Run` showed the pass spent about 630 ms in `CollectClasses` and 197 ms in `ConstLocalMarker`, while `WalkBlock` itself took only 28 ms on `scale-cfa-early-returns`.
- `ConstLocalMarker` now records whether any class declaration was seen during its existing walk, and `DeadArmPruner` skips `CollectClasses` when no classes exist. Identifier walking also performs one binding lookup instead of separate `Touch` and `Escape` lookups.
- `scale-cfa-early-returns`: AST rewriting dropped from about 2.26 s to 1.36 s and total decompilation from about 4.05 s to 3.06 s after Phase 2/3, with byte-identical output.
- `scale-cfa-dispatch-linear`: total decompilation measured 2.57 s with byte-identical output.
- `scale-closure-loop-captures`: remained at 0.368 s with byte-identical output.
- `ConstLocalMarker` now avoids pushing a new scope for blocks with no direct declarations, avoiding quadratic scope walks on deeply nested `elseif` chains. This dropped `scale-cfa-early-returns` AST rewriting from 1.57 s to 1.15 s and total decompilation from 3.28 s to 2.95 s; clean follow-up runs measured 2.05 s on dispatch and 2.76 s on early-returns, all with byte-identical output.
- Verification: full suite 1365/1365 passed and all 23 stress samples passed.

## Phase 3: Final naming and alias/reroll passes

Problem sites: `ParameterAliasEliminator.hpp:19`, `ParameterAliasEliminator.hpp:217`, `LoopReroller.hpp`, and `Final Naming` passes.

Observed issue:

- `Parameter Alias Eliminator` accounts for roughly 0.35 s of final naming on `scale-cfa-early-returns`.
- Alias elimination rebuilds a full `Usage` scan and repeatedly performs recursive `ReplaceInStatement` walks per removed alias.

Planned changes:

1. Build one usage snapshot per block and remove independent aliases in a batch; only rescan when alias chains require another fixed-point pass.
2. Replace repeated subtree rewrites with a single rename map traversal per fixed-point iteration.
3. Profile and optimize `Loop Reroller` only after Phase 1 and 2; avoid speculative changes to loop transformation logic.
4. Keep alias semantics constraints: repeat-body aliases visible to `until`, nested-function capture isolation, and typed alias handling.

Acceptance:

- Final naming under 0.15 s on `scale-cfa-early-returns`.
- Alias/rename/SSA regression tests and execution parity unchanged.

## Phase 4: Lifter, CFA, and type propagation

Only start after the rewriter wins are measured:

1. Profile AST lifting (0.77-0.95 s on the dispatch/early-return cases), CFA block construction (0.44-0.46 s), and Roblox type/name propagation (0.48 s).
2. Target repeated map/set lookups, block signature hashing, and dominance/liveness queries with caching keyed by graph generation.
3. Keep CFA/SSA correctness barriers intact; avoid changing graph transformations in this phase.

Acceptance:

- No stage regresses beyond noise after earlier phases.
- Median total time reduced on dispatch/early-return cases by at least 20% beyond rewriter wins where feasible.

### Phase 4 result (implemented 2026-12-19)

VTune on `scale-cfa-early-returns` and `scale-cfa-dispatch-linear` after the rewriter phases showed three remaining hot spots:

- `ConstLiteralFolder::Lookup` plus its string hashing (~9% of early-returns): each lookup re-hashed the name in every enclosing scope. It now keeps one binding stack per name with a per-scope undo list, so a lookup is one probe.
- `ASTLifter::ReachingDefinition` (~3-5%): it stepped the whole idom chain per query. It now builds, per queried register, the nearest defining block up the dominator tree (dominator-tree preorder), so a query hops only between defining ancestors.
- `ASTLifter::IsInnermostLoopLatch` and the shared-region walk (~5% of dispatch): they searched the lifting stack linearly on every edge. A per-block counter now makes membership O(1).

After these changes no single function besides `malloc` is above ~4% of either profile.

Results (CLI, release, byte-identical output on all four cases):

| Case | Before | After |
| --- | ---: | ---: |
| `scale-cfa-early-returns` | 4.71 s | 2.47 s |
| `scale-cfa-dispatch-linear` | 2.35 s | 1.77 s |
| `scale-closure-loop-captures` | 0.75 s | 0.43 s |
| `scale-cfa-deep-nesting` | 0.87 s | 0.80 s |

Verification:

- Full suite: 1363/1363 passed.
- Full RLB release run: artificial 0.9722, cfa 0.9818, impossible 1.0, normal 0.9863, obfuscated 0.9947, oop 0.9851, optimization 1.0, rare 0.9918, recovery 0.9891, red_team 0.9994, scale 0.8314, ssa 0.9045, types 0.9652.
- The four non-ok RLB cases are pre-existing: `artificial-garbage-collector` and `hell-hand-life-grid` (behavior-mismatch), `game-mazegenerator-world-manager` and `hell-rw-iter-il-numfor-float-limit` (number-changed). Their output is identical between the HEAD build and this build.
- Scale RLB total: 65.4 s (2026-12-18) to 49.4 s. `scale-closure-loop-captures` went from 21.9 s to 0.5 s. Small cases timed slower on the server under host load (a background defragmenter was running). A same-toolchain A/B of the HEAD and changed CLIs showed equal or faster times with identical output.

## Measurement and regression gates

Run before and after each phase:

1. Release build with `vcvars64.bat` and debug test build.
2. `ctest --test-dir cmake-build-debug --output-on-failure -j 8` including the Linux CI `tests.yml` workflow.
3. `Samples/StressTests/run_all.ps1` for decompile/parse coverage.
4. Timing matrix over the representative large inputs:
   - `scale-closure-loop-captures`
   - `scale-cfa-early-returns`
   - `scale-cfa-dispatch-linear`
   - `scale-cfa-deep-nesting`
   - plus at least one SSA, types, and closure-heavy sample.
5. Compare decompiled output hashes before/after on cases where optimization must not alter output. Any output difference needs semantic/execution trace verification and must be intentional.
6. Verify red-team edge cases, especially `nested-if-8000`, deep loop nesting, large statement trees, and malformed/hostile bytecode rejection.
7. Record each phase result in this file and commit each root-cause optimization separately.

## Performance budget targets

| Case | Baseline | Target |
| --- | ---: | ---: |
| `scale-closure-loop-captures` | 24.4 s | < 2.0 s |
| `scale-cfa-early-returns` | 4.4 s | < 2.5 s |
| `scale-cfa-dispatch-linear` | 2.9 s | < 1.8 s |
| `scale-cfa-deep-nesting` | 0.79 s | < 0.50 s |
| Full test suite | 1365 tests | 100% pass, no new skips |
