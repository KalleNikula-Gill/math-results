# Lean verification

The lower-floor divisibility lemma and exact least crossing at n=709. No logarithmic threshold or density-one theorem in Lean.

From this directory, run `lean Proof.lean` using the pinned toolchain. The source prints the axiom dependencies of its headline declarations.

The finite computation uses `native_decide` and therefore relies on Lean’s native compiler.
