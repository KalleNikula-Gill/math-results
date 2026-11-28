# Exact stacking numbers for the triangle and pentagon

`OddStack.triangle_exact` and `OddStack.pentagon_exact` prove that the **least** all-stacking totals, among totals at least two, are 4 and 8 respectively. The first result covers all 15 configurations at the critical total and the second all 495. Each smaller eligible total has an explicit losing witness.

The model lists nonnegative pile sizes in cyclic order. A move removes two from one vertex and adds one to an adjacent vertex. `Stacks` is inductive, so describes an arbitrary finite sequence ending at a configuration with exactly one occupied vertex. The generic `wins_iff` identifies this unrestricted relation with exhaustive bounded search: each legal move lowers the sum by exactly one. The enumerator `configs` is proved to include every state of the claimed length and total.

**Scope:** No claim about C7 or any larger odd cycle is formalized here. In particular the uniform formula for cycle length at least seven and the all-family obstruction are not derived.

Run with Lean 4.24.0 (standard library only):

    lean -DwarningAsError=true OddStack.lean

The pentagon upper bound uses 495 short move sequences embedded in the source. An entry is a base-100 code, least significant digit first; a digit 10*i+j moves from i to j. The kernel checks every move, the final stacking condition, and complete coverage. The certificate generator is not part of the trusted base.

The file ends with axiom reports. **Both** results depend only on `propext` and `Quot.sound`. No native-decide/compiler-trust axioms, custom axioms, or proof placeholders are used.
