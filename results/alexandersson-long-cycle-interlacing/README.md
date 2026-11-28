# Alexandersson's long-cycle excedance interlacing

**Lean status:** Partial relative to the original all-size problem. The restricted statements below have Lean proofs. The bounded remainder has not been verified.

For a permutation on n labels, an excedance is an index i with i < σ(i). Let E(n,k) enumerate permutations by excedances when every cycle has length at least k. With the common factor at zero removed, the consecutive enumerators have simple, negative, strictly interlacing roots in the regions of Theorem 1 in the [manuscript](paper/minimum-cycle-interlacing.pdf). In particular, all admissible k work when n ≥ 64·10³². Consequently at most finitely many pairs remain unresolved. This does not establish that any exceptions exist.

With Lean 4.24.0 and pinned Mathlib, run these commands from [lean/](lean/):

    lake build
    lake env lean ReplayTop.lean

The checkpoint replay used compiled project modules. A fresh build of this package has not been independently replayed. The finite theorem uses native evaluation (compiler trust); the analytic common threshold and finiteness declarations use only propext, Classical.choice, and Quot.sound. See [axiom replay output](lean/replay-axioms.txt).

AI-assisted manuscript; not externally refereed.
