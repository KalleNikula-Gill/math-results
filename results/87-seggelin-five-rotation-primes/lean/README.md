# Lean verification

The full five-output decimal theorem is formally proved for standard natural-number primality: a prime and its first five successive rotate-and-add outputs cannot all be prime. The sharp witness chains and extension to other radices are not formalized.

The rotation swaps the two outer decimal blocks and fixes the middle digit when present. The proof uses Mathlib’s standard primality and decimal logarithm, and contains no native checks.

From this directory, run `lake update`, `lake exe cache get`, then `lake env lean Proof.lean` with the pinned Lean toolchain. The source prints the axiom dependencies of the theorem.
