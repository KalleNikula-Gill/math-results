# Lean verification

Exact arithmetic for the 211-digit triangular-sum example and the coordinate identity underlying the triangular-to-square conversion; no representation count or asymptotic argument in Lean.

From this directory, run `lean Proof.lean` using the pinned toolchain. The source prints the axiom dependencies of its headline declarations.

The finite computation uses `native_decide` and therefore relies on Lean’s native compiler.
