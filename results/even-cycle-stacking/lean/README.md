# Even-cycle stacking: formal lower bound

`EvenStack.even_cycle_lower_bound` says that for every integer `n ≥ 2` and every mass `t` with `2 ≤ t < 2 * 2^n - 1`, there is a configuration of exactly `t` pebbles on the cycle of order `2*n` that cannot stack. The model defines undirected adjacency (including the wrap edge), configurations as natural-number vertex counts, steps as removing two pebbles at a source and adding one at an adjacent vertex, and stacking as finite reachability of a positive single pile.

The explicit almost-extremal witness in `even_cycle_obstruction` has `2 * 2^n - 3` pebbles at 0 and one at vertex `n`. Its alternating charge is zero modulo 3, so any final pile must contain at least three pebbles. Tracking the marked antipodal pebble gives a monotone potential: the total distance weight of the ordinary pebbles minus twice the distance weight of the marked pebble, with distance weight `2^radius`. The initial value is -3, while a stack of at least three has nonnegative value. The proof then gives singleton obstructions up to the order of the cycle and propagates losing states to all remaining subthreshold sizes.

This verifies the uniform **lower bound only**. Neither the matching upper bound nor the external finite computations are formalized.

## Replay

With elan installed, use Lean 4.24.0 and the pinned Mathlib checkout from this directory:

    lake update
    lake exe cache get
    lake env lean -DwarningAsError=true EvenStack.lean

The source prints the axiom footprint of both public theorems: `propext`, `Classical.choice`, and `Quot.sound`. It uses no custom axioms, placeholders, or `native_decide`. Lean's kernel and its imported environment are trusted; the replay does not separately validate the Lean compiler/toolchain or rebuild mathlib from source.
