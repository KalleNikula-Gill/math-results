# Lean verification

Mod-101 inverse certificate for the order-14 Hankel matrix and unit/seed sanity checks; no Pell reduction or recurrence minimality theorem in Lean.

From this directory, run `lean Proof.lean` using the pinned toolchain. The source prints the axiom dependencies of its headline declarations.

The finite computation uses `native_decide` and therefore relies on Lean’s native compiler.
