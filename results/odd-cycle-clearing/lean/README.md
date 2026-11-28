# Odd-cycle clearing: uniform lower bound

`OddClear.clearing_lower_bound` proves that, for every odd cycle with
$2n+1$ vertices and every allowed exact total $t\ge 2$ below $3\cdot2^n-2$,
not every configuration of total $t$ can be cleared to exactly one pebble.
`OddClear.no_pure_pile_clear` proves the obstruction at $t=3\cdot2^n-3$
for the single-origin pile and every proposed final vertex.

A configuration is a list representing the multiset of pebble positions in
`Fin (2*n+1)`. A legal move consumes two pebbles at one vertex and adds one
at a modular neighbor, with list order irrelevant. The proof records the
ancestry of every current pebble and preserves the total number of leaves.
In the integer lift from a pure pile, a monochromatic ancestry has nonzero
leaf count modulo three. Opposite-parity ancestry branches require at least
$3\cdot2^n$ leaves, using the distance between distinct multiples of the cycle
length. The last part connects the $3\cdot2^n-3$ example to the least exact
universal threshold, using singleton masks and monotonicity above the vertex
count.

This package does not formalize the matching upper bound, cutoff, or any
finite certificate. It corresponds to the “Self-contained lower bound” section
of `results/odd-cycle-clearing/PROOF.md` at reference commit
`a1f0200de6de1c855e4926b167708227e50f4465`.

## Replay

With Lean 4.24.0 (see `lean-toolchain`), run:

```sh
lean -DwarningAsError=true OddClear.lean
```

Only Lean's bundled library is imported. No Mathlib, native computation,
external verifier, custom axioms, or admitted proof is used.
