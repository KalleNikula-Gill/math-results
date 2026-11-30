# Lean verification

`FactorialFamily.lean` proves the exact threshold for the family, arbitrarily large counterexamples to the prime-threshold formula, and unbounded error. These theorems use Mathlib and do not use native computation. `Check.lean` separately verifies the million-digit length and sample valuation data, using native finite computation.

With Elan and the pinned Lean 4.24.0 toolchain, run `lake exe cache get`, then `lake build` from this directory. See [verification transcript](verification.txt) for the axiom reports.
