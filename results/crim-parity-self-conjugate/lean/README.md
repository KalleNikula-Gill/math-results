# CRIM Conjecture 9: parity self-conjugate partitions

**Partial verification, Lean 4.24.0 and Mathlib.** Scope: arbitrary finite
partitions in positive run-length block coordinates. An input list
`(a,b)::w` encodes a block with (a+1) horizontal and (b+1) vertical
steps. The empty list encodes the empty partition.

* `ParitySelfConjugate.lean` proves the parity-to-multiplicity implication
  for actual padded column heights, defines the literal sorted row list,
  proves that reversing left-to-right column heights gives exactly the
  rows of the transposed blocks, and identifies the literal row operation
  that adds an odd outer hook.
* `parity_peel_iff_stack` proves that within parity self-conjugate
  partitions, the manuscript's peel statistic is odd exactly for odd
  self-conjugate hook stacks around `[1]`. In particular it proves
  that coverage by the two peel runs forces exact self-conjugacy,
  not merely parity self-conjugacy.
* `StackWinning.lean` proves `odd_stack_winning` without assuming the peel
  outcome rule. It analyzes the transition on each arbitrary odd hook
  layer in the separately verified normal-play automaton from
  `BoundaryGame.lean`.

**Remaining:** The converse game implication (a winning parity
self-conjugate partition must be an odd hook stack) is not claimed.
The checked closed-form peel statistic has not been identified in Lean
with actual normal play for all parity self-conjugate partitions. The
converse follows from that link on this family, whose even boundary
length is checked by `shapeParity_even_boundary`.

Run `the commands below` with the sibling toolchain and Mathlib build, or set
`LEAN_TOOLCHAIN_DIR` and `MATHLIB_DIR` to corresponding locations.
Warnings are treated as errors, and the output prints axiom
dependencies for all headline declarations.

## Replay
With elan installed, from this directory run:
```sh
lake update
lake exe cache get
lean -DwarningAsError=true -o BoundaryGame.olean BoundaryGame.lean
LEAN_PATH=".${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true -o ParitySelfConjugate.olean ParitySelfConjugate.lean
LEAN_PATH=".${LEAN_PATH:+:$LEAN_PATH}" lake env lean -DwarningAsError=true StackWinning.lean
```
