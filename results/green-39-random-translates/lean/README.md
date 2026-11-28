# Green 39: deterministic fragments only

Checked in Lean 4.24.0 against Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7.
With the pinned toolchain:
`lake update`, `lake exe cache get`, then `lake env lean -DwarningAsError=true GreenPacking.lean`.
The four axiom reports are in check.txt.

1. §1: deleting at most one endpoint per unordered conflicting pair of occurrences leaves a packing, with distinct origins and disjoint supports.
2. §1: the union of supports of a fixed packing P of j-witnesses is a certificate of size at most j|P|. For every alternative sample in which no surviving subpacking has size greater than u, at least |P|−u certificate coordinates are absent. Instantiated with actual supports x−J for occurrences (x,J), not just an abstract graph.
3. §3: after retaining only B-labels in at most one high-overlap translate X+s, each representation has at most one aligned partner.

No probabilistic concentration inequality, random conflict estimates, typical-event construction, or asymptotic covering theorem is formalized.
