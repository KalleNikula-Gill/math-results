# Lean verification

All 234 supplied cycles for both signs at 117 primes, and finite obstruction searches for p=3, 5, 7, and 11. The graph and character-sum arguments above the cutoff are not formalized.

From this directory, run `lean Proof.lean` using the pinned toolchain. The source prints the axiom dependencies of its headline declarations.

The finite computation uses `native_decide` and therefore relies on Lean’s native compiler.
