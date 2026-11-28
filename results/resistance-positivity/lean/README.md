# Resistance positivity: Lean 4 certificate

Source: [weighted obstruction and toughness argument](https://github.com/KalleNikula-Gill/math-results/blob/main/results/resistance-positivity/PROOF.md).

`Resistance.lean` defines the actual graph family, using module vertices in the order x, y, z, t, a, b and a separate type for the universal vertices. Its edge weights are the sum of its two endpoint weights. The finite graph type and its connectivity and tree predicates come from mathlib.

The cost lower bound does not rely on an implementation of Kruskal's algorithm. Instead, four explicit partitions force lower bounds on crossing-edge counts. Each quotient of a connected subgraph is connected, so the number of crossing edges is at least the number of labels minus one. Summing the four bounds gives the claimed lower bound, even without assuming acyclicity.

For the 74-vertex instance, `graph74_weighted_obstruction` proves the exact MST optimum 160, twice the total vertex weight of 80, and proves that a second spanning tree has strictly larger cost. The explicit rooted parent maps give spanning trees of costs 160 and 164.

The displayed deleting set has size `3*m + ell`, and its complement has exactly `2*m + 1` connected components when `m > 0`. In particular the 74-vertex case has an exhibited cut deleting 38 vertices and leaving 25 components.

The linked source also uses a lower bound on toughness over *all* deleting sets and the transfer-current identity relating weighted random spanning trees to effective resistance. Neither argument is covered by this Lean certificate.

### Replay

With Lean 4.24.0 and mathlib at the revision in `lakefile.toml`:

```sh
lake update
lake exe cache get Mathlib/Combinatorics/SimpleGraph/Acyclic.lean Mathlib/Tactic/FinCases.lean Mathlib/Tactic/NormNum.lean
lake env lean Resistance.lean
```

The theorem file treats warnings as errors and prints the axiom dependencies.
