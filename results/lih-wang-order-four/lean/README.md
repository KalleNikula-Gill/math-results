# Lean verification of Lih–Wang in order four: algebraic core

`LihWangSOS.lean` verifies the published exact sum-of-squares identity, the
nonnegativity of its right side, the resulting quartic bound in the nine
coordinates of the published parametrization, and the final scalar
implication. The permanent polynomial here is the explicit defining
24-term sum on the entries of the signed transform. The 792 weighted square
summands are grouped by identical normalized cubics, allowing an overall
sign change before squaring; the generator reconstructs those groups from
the original certificate. The intermediate expanded polynomials are also
checked by Lean. Python generation is not a trusted proof step.

`MatrixReduction.lean` proves the order-four matrix inequality assuming the
quartic estimate for all centered matrices. It checks the centered permanent
expansion, the doubly stochastic moment bound, and the use of the scalar
implication separately. The quartic estimate is a theorem hypothesis, not an
axiom or an admitted proof.
This does not yet verify that every centered matrix admits that
parametrization with the stated norm, nor the larger-order extension.

Reproduce the exact certificate check with:
```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true LihWangSOS.lean
```

Check the matrix reduction separately:
```sh
lake build LihWangScalar
lake env lean -DwarningAsError=true MatrixReduction.lean
```
