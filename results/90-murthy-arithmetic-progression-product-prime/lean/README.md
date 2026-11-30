# Lean verification

The full quantified n=12 minimum, primality, and uniqueness theorem. The n=24, 33, 39, 51, and 52 calculations are not formalized.

From this directory, run `lake update`, `lake exe cache get`, then `lake env lean Proof.lean` using the pinned toolchain. The source prints the axiom dependencies of its headline declarations.

The finite computation uses `native_decide` and therefore relies on Lean’s native compiler.
