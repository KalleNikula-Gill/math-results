# Lih–Wang permanent inequality in order four, in Lean

`LihWangOrderFour.lih_wang_order_four` states that for every real
doubly stochastic 4×4 matrix A and every α ∈ [1/2, 1],
the permanent of αJ+(1−α)A is at most
α per(J)+(1−α) per(A),
where J has every entry 1/4. The statement uses Mathlib's
`Matrix.permanent` and has no quartic hypothesis. The higher-order
extension in the prose proof is not formalized here.

- `LihWangSOS.lean` checks the exact published sum-of-squares certificate
  and derives the nine-coordinate quartic bound. The 792 weighted squares
  are grouped by equal cubics up to an overall sign. The Python generator
  is not a trusted proof step: Lean checks the polynomial identities.
- `LihWangScalar.lean` checks the final scalar implication.
- `MatrixReduction.lean` checks the permanent expansion and the weighted
  square estimate, deriving the matrix inequality from the quartic bound.
- `LihWangOrderFour.lean` supplies the missing quartic bound for an arbitrary
  centered 4×4 matrix by checking the parametrization, norm and
  permanent, then proves the unconditional result.

## Reproduce
```sh
lake update
lake exe cache get
lake build
lake env lean -DwarningAsError=true LihWangOrderFour.lean
```
