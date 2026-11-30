# Lean verification

The first six witnesses and their trial-division and prefix checks; also the interval-width identity. The use of analytic prime distribution and the 1,001-digit prime are not formalized.

From this directory, run `lean Proof.lean` using the pinned toolchain. The source prints the axiom dependencies of its headline declarations.

The finite computation uses `native_decide` and therefore relies on Lean’s native compiler.
