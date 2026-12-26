# Decompiler bug patterns

Wrong output found by the fuzzer and by hand-made programs in December 2026, sorted by cause. Read the rule of a class
before touching code it covers. When a bug is fixed, look for the same mistake in the other places of its class.

"Accident" means nobody saw the case. "Decision" means it was chosen, was right for what was known then, and stopped
being right later.

| # | Class | How it got in |
|---|---|---|
| 1 | A table keyed by position is not moved with the code | Accident |
| 2 | A rule is missing in a twin handler | Accident |
| 3 | Names are taken for variables | Accident |
| 4 | Reads and writes that no operand shows | Accident |
| 5 | A kind nobody handled | Accident |
| 6 | Work repeated until it explodes | Accident |
| 7 | One copy, two users | Decision |
| 8 | The compiler and the VM disagree | Not known |
| 9 | Limits | Decision, first set for common shapes only |
| 10 | Order and effects | Accident |
| 11 | Cleaning up what the reader did not ask for | Decision |
| 12 | Code order is taken for time order | Accident |
| 13 | A kept result forgets what making it did | Decision |
| 14 | Two passes decide the same thing apart | Accident |
| 15 | Our own edit is read as the compiler's evidence | Accident |
| 16 | The graph's links are taken for the flow of the code | Accident |

## 1. A table keyed by position is not moved with the code

Typed-local ranges, line tables and inline origins are indexed by instruction number. A step that moves, inserts or
removes instructions has to move all of them.

- A method call behind a rebuilt inlined call lost all results but the first: the range of a typed local still pointed
  at the old position. The same mistake gave many needless locals.
- `NormalizeLayout` moved the code but not `inlineLine`. The step that inserts one jump had the same hole, and forgot the
  ranges of the locals and `codeMovedTo` too.
- `NormalizeLayout` drops the recorded local names, because their ranges end. A step ahead of it that moved the start of a
  generic loop for no need sent plain compiler output there, and the function lost its names. Do not move code that
  already lies where its reader wants it.
- A rewriter replaced nodes and looked variables up by node address. A freed node's address went to a new one, which
  then answered for the old. Replaced nodes stay alive until the table that knows them is gone.
- The stores a removed dispatcher leaves behind were listed by position before the lift. A lift that has to share blocks
  lays the code out again and starts over, and the list then dropped other values' definitions. It holds registers now,
  and the positions are looked up when a lift begins. Keep no position where it can be asked for.
- Cause: `202bac8f` dropped local ranges when it laid code out again, and `4db45562` began to read typed ranges one day
  later. `a975c94c` (splicing) was older than both. `df1685a2` added `codeMovedTo` for one mover only.
- Test: "every result of a method call reaches the call around it after an inlined call".

**Rule.** A new table keyed by instruction, block, version or register: list every mover (`Splice`, `NormalizeLayout`,
threading, routes, block copies, every undo) and handle the table in each. A new mover: list every table.

## 2. A rule is missing in a twin handler

- A value written over an open variable is an assignment. Closures did not follow that rule (`NEWCLOSURE`, `DUPCLOSURE`).
- Renaming a captured variable was done with debug names and not without them.
- The operand order of a comparison was read from one of two sets that both decide it.
- Cause: `1cbccb80` and `b434ff0a` each fixed the handler of the failing sample.
- Declarations moved out of a scope knew `local a = f()` but not `local a, b = f()`, in four functions of one pass.
- `v = { v[1] }` was guarded against reading itself, `v = { #v }` was not, and the pass never came back.
- `repeat local c = d until c == f()` was printed as `until d == f()`. `ShouldInline` asks whether `f` can change `d`; the
  path that folds locals into an `until` did not.
- A value both arms of a test write goes to a variable declared ahead of it. An arm that writes it in a test of its own,
  whose other way leaves the loop, kept a `local` for itself, and the code behind added to `nil`.
- A function that holds itself kept a name of its own as `v = function`, and not as `function v()`, nor where its register
  merges with an older value: the copy it was given was taken before the function was made.
- Tests: "a captured function given two new bodies in one arm", "a loop that ends on a comparison of two calls with side
  effects", "a list built from its own length", "a value read ahead of the call it is compared with", "what an inner branch
  next to a way out writes goes to the variable of the merge", "a function that takes itself by value is itself in a merged
  register too".

**Rule.** After fixing a handler, open its twins: field, index and number index; closure and constant closure; `while`,
`repeat` and both `for`; both arms; with and without debug names. Put the rule in one function that all of them call.

## 3. Names are taken for variables

- A list item moved because an outer variable had the name it reads.
- Two inlined functions each had a parameter `x`; both became one variable.
- A local named like a library table or function hid it from code the decompiler wrote.
- `64d261c6` renamed one value of a captured variable and left its other values under the old name.
- Two locals of one name, both open at one time: the second `local f` became `f = nil`, and the functions made before it
  saw the change.
- A register held two locals of one name in turn. A reader looked back past the second to a statement that read the
  first, and took the second one's `nil` for it: `x and 1 or 2` became `2`.
- A test kept for its effects was written as `local _ = a == b`, ahead of an arm that reads a local the source calls `_`.
  The check for that name looked at the code behind the test, before the arm was put there.
- With the recorded locals gone, two functions capturing one parameter got two names for it, and only one was declared.
- The first value of a captured variable kept its register's default name, and so did an unrelated value written to that
  register later: `n` captured in one arm was `nil` once another arm had run.
- `x += 1` was written under the name of the value it updates, after the pass that keeps names apart had run on the
  other one. The next local of that name took over its reads.
- A free name was looked for among the variables open so far. A register written further down already had it.
- A local opened on the way out of a `repeat` had the name of the variable its test reads.
- A constant put in a register only to be captured has no recorded local. It took the name the closure uses, which was also
  that of an outer variable the function writes further down.
- `local x = a or b` behind a loop: its first value was written without `local`, as the register had held another local.
  The loop's own `x` then lost its `local` to one declaration ahead of both.
- What one arm works out for the code behind the branch was left to the pass that puts a `local` over names without one.
  An older local of the same register had the name, so the read behind the branch got that one's value.
- Tests: "two inlined helpers whose parameters share a name, one chosen by a test", "a local hides the library its list
  is made with", "a local function given a new body beside a captured one of its name", "a shared variable keeps its
  register's later values out of its name", "a function's own name is numbered past every value's", "a value a closure
  took goes by the local that opens on it", "a local opened on the way out does not hide the variable the loop tests",
  "a value read back past a later local of the same register is the earlier one", "what one arm works out for the code
  behind the branch is not an older local of its register".

**Rule.** Compare bindings (`ScopeMap`), never strings. A renamer renames every value of a cell or none. A declaration
put ahead of a loop first asks whether the variable already holds a value there; if it does, the new one hides it.

## 4. Reads and writes that no operand shows

Captured variables live in registers. Merges, `CLOSEUPVALS`, register ranges and unreachable code read or write registers
without naming them.

- A captured variable was closed and its register used again; both were taken for one variable.
- A rebuilt call took an argument from a test that a decided branch had cut off. The load ahead of that test was gone, and
  the program was refused for reading a register never written. A read no path reaches has no value to give.
- A variable stayed open around a loop, and an inlined call that filled it was given no result.
- A result that only unreachable code reads was dropped, though that code is kept.
- Values set on the way out of a loop were read at their old state after it.
- A cell opened in one arm was written outside that arm, and each write got a variable of its own.
- A function that holds itself was taken for a new value of the register it sits in.
- `a = a` was taken for a new value nobody reads, and the call that had made `a` went with it.
- `repeat local x = if c then a else b`, with a closure that changes `x`, got no local of its own where the register had held
  an older one: the values meet in the loop's last block, which was taken for a place outside the body. All turns then
  shared one variable. `local x = 1`, written again in an arm for a closure, had the same in every loop: the older local
  dominates the body, so it was taken for the one written. A cell each pass closes was declared in that pass. The prover had
  it as "a variable closures share holds different values", open, not broken: its runs did not call a kept function a second
  time.
- Asking for a register's name marked the register as declared. A caller that asked too early printed no `local`, and the
  value went to a global.
- A call whose result nobody reads was printed without one, though a named local opens with it.
- Cause: `a975c94c` found the results of an inlined call by the SSA users of its registers. A cell has none.
- Tests: "a recovered call takes no argument from code its decided tests cut off", "a cell closed by an inlined body, its
  register taken again before a return inside a loop", "a variable a loop shares with its closures, first given by an
  inlined call", "two ways out of a loop set the values read after it".

**Rule.** "Is this register read later?" must ask four things: operands, ranges, merges, open cells. Unreachable code
counts as long as it is printed.

## 5. A kind nobody handled

- A function may be the value a condition starts with. `a8b09850` allowed any value there, and a function kept in a local
  lost its declaration.
- Test: "a function declared in an arm and called with a chosen argument".

**Rule.** A list of kinds ends in "anything else: do nothing", never in "anything else: harmless".

## 6. Work repeated until it explodes

- Rebuilding an inlined call tried every shorter end, and each try did the same for the calls inside it. 26 lines took
  12 seconds.
- Cause: two recursions, each fine alone, added in two changes (`1cbccb80`).
- Test: "many calls inlined into one statement after another, each leaving early".

**Rule.** Any "try again with less" remembers what it refused. Time each new search at n, 2n and 4n nested copies.

## 7. One copy, two users

- `9a11feaa` lifts every function once, however many places create it. That was a decision for speed and correct, since
  nobody changed a lifted function afterwards. Inlined-call recovery later wrote into that copy for one creator and broke
  the others.
- Now functions are shared first, the result is checked (`LacksCapture`), and only a failing program is lifted again with
  a copy per creator.
- Tests: "a function nested in an inlined one uses a value of its caller", "copies of a body share the closure each keeps
  in a variable of its own".

**Rule.** Before writing into an object, find out who else holds it. State the assumption next to the shared object, and
check it in code where that is cheap.

## 8. The compiler and the VM disagree

- The compiler folds `x ^ 0.5` with `pow`; the VM uses `sqrt`. They differ for negative zero and minus infinity. Powers of
  2 and 3 differ in the last digit.
- Swapping `2 * x` to `x * 2` changes which metamethod runs and which error is raised. At -O2 the compiler does it itself
  once it takes `x` for a number, for which the value `x` is declared with is enough, alone or in a list.
- `acc + f()` reads an upvalue before the call and a local after it. Where the compiler writes a function out in its
  caller, the upvalue is a local, so the same source does something else at -O2. A call is rebuilt from such a body only
  if both reads are part of one expression.
- `local f; f = function() return f end` became `local function f`. A function that takes only itself, functions and the
  chunk's own locals is made once and shared, unless one of those is written. Two calls gave one function where the
  source gives two.
- Tests: "roots of zeros below and above zero", "a function called in place adds a value that is no number".

**Rule.** Before moving a constant into or out of an expression, read both the folding code of the compiler and the fast
path of the VM. Check `nan`, `inf`, `-0`, strings and tables.

## 9. Limits

- Luau allows 200 locals, 255 registers and a fixed nesting depth. Output went past them for sums passed to calls and for
  tests nested in tests, which `LocalLimiter` (`de9b2b0f`) and `DeepChainSplitter` (`45593671`) did not cover.
- 190 locals fit and the program still did not compile: a call with many arguments needs a register for each beside them.
  A counter has to count what the limit counts, and to know the most a statement holds at one time.
- Tests: "A long sum passed to a call fits the registers beside many locals", "Tests nested past the locals Luau allows
  take over the variables of those done with", "A long call among many live locals leaves room for its registers".

**Rule.** A step that stops at a budget leaves its input as it was. For each limit, test one below, at and one above.

## 10. Order and effects

- Stores to a table were put back into its constructor past a call or a metamethod that reads or changes it.
- One assignment stored into a place its own names had chosen, then changed those names.
- `local s = G  if f() == s` was printed as `f() == G`. `<` can be turned round so that what was read first stands first;
  `==` cannot, because `__eq` takes its operands in order. The local has to stay.
- Folding an operand such as `x + 0` down to a bare local moved the read of that local behind the right operand, which
  can change it. An operand that is worked out is read at once; a bare local is read when the operation runs.
- `n = push(n) log[#log + 1] = 1`, two statements on one line, became `n, log[#log + 1] = push(n), 1`. A list works out
  where it stores before any of its values, so `#log` was read ahead of the call.
- `AND` and `OR` read both registers. `local x = t.k  x = a and x` became `a and t.k`, which reads `t.k` only at times. The
  rule knew field reads and calls, not a global's field read as an import. Taught that, it still stood below an earlier
  `return true` for registers written before. A rule that says "never" goes ahead of the ones that say "yes".
- A constructor that names a field twice stored both values into the one slot its template left. The call in the first
  value went with it.
- Tests: "a store of a line is written again by a call or a metamethod after it", "one assignment stores into a place its
  own names chose, then changes them", "a list item computed from a call after a named field", "a field read from a global
  ahead of a choice is read whichever way it goes", "both values of a field named twice in a constructor are worked out".

**Rule.** A value may pass a statement only when neither can see the other: calls, metamethods, errors, cells, globals.

## 11. Cleaning up what the reader did not ask for

- Tests on constants, dead branches and unused values were removed by default because the output looked shorter. The
  program printed was then not the program compiled, and a constant changed by hand no longer had its test.

**Rule.** By default everything the bytecode holds is printed. Removal belongs to `--optimize-ir`.

## 12. Code order is taken for time order

Inside a loop, code further up also runs after code further down.

- A write above a capture, in the same loop, writes the variable the function of the turn before holds. It was named as
  another variable.
- "This block is in no loop" was read as "it runs before the capture". An arm that returns is in no loop, yet it runs
  after turns that captured.
- A write inside a declaring scope was taken to end the value of the scope before it.
- The scan for the fields of `local t = {}` went on until the next jump. A `repeat` starts without one, so `t[1] = i + 1`
  in its body moved into the constructor and ran once.
- With `--optimize-ir`, `x = 1  call()  if x then … keep(function() x = nil end) end` in a loop lost its test. The function
  stands below the test, but the one of the turn before is what `call` runs.
- Tests: the programs of `Fission.Tests/Fixtures/proven.luau` about shared variables in loops.

**Rule.** "Before" means dominates and cannot be reached again. For anything a loop encloses, start at the head of the
outermost loop, and ask what reaches what, not what comes first.

## 13. A kept result forgets what making it did

- A table's text was kept and used a second time. Its stores were marked as written only when it was made, so the second
  use printed them again.
- Cause: the text was kept for speed, and nobody asked what else the function that made it had changed.

**Rule.** What is kept holds the result and every mark that making it set. Using it sets them again.

## 14. Two passes decide the same thing apart

- One pass opens a captured variable, another names it, a third decides whether a write declares or assigns. Each asked a
  question of its own, and they disagreed for variables written again outside the arm that shared them.
- An operand order was picked for a condition in one place and assumed in another.
- The start and the end of a numeric loop were matched by the code a pass begins with. Around a state machine that always
  goes one way a loop is entered past that code: the start became a loop of its own, and the end a test of registers that
  loop had hidden. The two are now matched by whether one leads to the other, and are spelled out together or not at all.

**Rule.** One function answers a question. When a second place needs the answer, it calls that function.

## 15. Our own edit is read as the compiler's evidence

Some shapes tell what the source looked like: a jump right after a test means an empty arm was written there.

- Copies of a `return` were joined by jumps of ours. When the graph was built a second time, those jumps counted as empty
  arms, and `if x then else ... end` was printed where the source returned early.
- A call put back into a function's own body and into the copies of it lands in other registers in each. Matching the two
  took one of our register copies for a read of the callee, and the outer call was not put back.
- The same goes for evidence that belongs to another function. A local that opens and stays ends an inlined region, but
  the callee's own locals open there too. A value left behind and never read shows that the call's result was wanted, but
  a comparison leaves one by itself.

**Rule.** An instruction we add is marked as ours, and whatever reads evidence skips it. A pass has to give the same answer
on a graph it has already changed.

## 16. The graph's links are taken for the flow of the code

The block graph links a loop's end straight to its start, links past empty blocks, and leaves out what a decided branch
cannot reach. The instructions still say otherwise.

- Code no link leads to was cleared once a dispatcher was gone. The own jump of a loop's end ran through part of it, and
  the loop lost its body.
- A decided branch was matched to its edge by the block its jump names. That block was empty and linked past, so the
  branch fed neither edge and the code behind it was decided on half the facts.
- "The blocks of this loop" were collected by walking back from its end. In a loop with two ways in that walk goes past the
  header up to the function's entry, and then no way in from outside is left to see. The loop was summed up from one way
  in, and a test the other way decides was folded.
- What a loop returns from inside its body was taken for the place where two arms meet, because no block of that code is
  part of the cycle. It was written in the loop and once more behind the test.
- Whether a merge takes a value from ahead of the test was asked of what it joins directly. A loop in one arm has a merge
  of its own that hands the older value on; the variable got a second declaration, and the other arm called `nil`.
- The arms that leave a loop are written inside it and are no blocks of its cycle. Variables read past a loop were declared
  ahead of it for the cycle's blocks alone, so an arm that said where to go on said it to a `local` of its own, and a state
  machine ran for ever. Two ways to declare such variables stood side by side; the one for routed code did not know arms.
- That second way also opened a new `local` where the variable was there already: one the loop reads first, one an outer
  loop carries, a parameter.
- Tests: "a state machine entered again from the arms of a loop in it goes on where each arm says", "with routes forced, a
  variable from ahead of a loop stays that variable in it", "a choice that may be nil is still tested inside a threaded state
  machine", "code a loop's end runs through is kept once a state machine is threaded", "what a loop in one arm returns from
  is no join of both arms", "a merge an older value comes to through a loop keeps that value's variable".

**Rule.** Whatever deletes or decides code asks the instructions (`ReachedCode`, `EdgeTaken`), not the links. A set found by
walking back from a loop's end is a loop only when it does not hold the function's entry. Code a loop's header dominates
belongs to that loop until its follow is reached.

## The prover

`Fission.Fuzzing --prove` counts through all small programs of a grammar, decompiles each at 30 settings, compiles the
output again and compares both programs step by step: same calls, same operands, same order, for every value the inputs
can take. Blocks that share no register and no merge cannot disturb each other, so small programs stand for large ones.

- `PROVEN`: the two programs do the same.
- `BROKEN`: they do not. The line starts with an ID; `--prove-replay <ID>` shows both programs and where they part.
- `OPEN`: the prover cannot tell. Such programs run in random worlds, where every value is an object that records what is
  done with it. Read open reasons as well: six wrong outputs were found in a list of 51 that the prover could not decide.
- `--prove-chunk <bytecode> <source>` pairs the functions of a compiled script with those of its decompiled source and
  proves each by itself, so that one open function hides no other. Run it over real scripts, not only over small ones.
- `--out DIR` keeps the state. Ctrl+C or a file `DIR/proof/stop` pauses; the same command goes on from there.
- An `OPEN` with the reason "a table starts with another size" can only show in the order `pairs` walks the table.
- The prover had holes of its own: a merged state that was skipped, table keys that are no number, `1 + m` taken for
  `m + 1`, a write reached only by a jump. Review rounds in which others try to have a wrong program proven found
  them. Change the prover only together with a run over altered programs that must stay unproven.
- Programs that were wrong once are in `Fission.Tests/Fixtures/proven.luau`, and the tests prove them at all settings.

## Why the tests did not catch them

- Each test covered one feature. Nearly every bug needed two or three together: an inlined call, a captured variable and a
  loop; a typed local behind a rebuilt call.
- The fuzzer drew statements at random but seldom let them share variables. Generators written for one mix of features,
  with few variables used everywhere, found bugs the general one never reached.
- Fixes were checked against the sample that failed, not against its neighbours.

## Before closing a bug

1. Name its class.
2. List the other places of that class and read each.
3. Add one program for the bug, one that does the same in another shape, and one look-alike that must not change.
4. If the class is new, add it here.
