# Lean check

Checks the 109 odd exponents below 219 and all smaller cubic arguments. The effective logarithmic cutoff and cubic-field reduction are not Lean-formalized.

Use Lean 4.24.0 (see `lean-toolchain`) and run `lean Check.lean` from this directory. This file uses Lean's bundled `Std`, not Mathlib. The [verification transcript](verification.txt) records the axiom report for the checked declarations. Any `Lean.trustCompiler` entry is from explicitly native finite computations. No placeholders or custom axioms are used.
