# Lean check

Checks the period-two branch, the two-step and reduced-step identities, strict descent arithmetic, and parity invariance. The full eventual classification and running-maximum asymptotic are not Lean-formalized.

Use Lean 4.24.0 (see `lean-toolchain`) and run `lean Check.lean` from this directory. This file uses Lean's bundled `Std`, not Mathlib. The [verification transcript](verification.txt) records the axiom report for the checked declarations. Any `Lean.trustCompiler` entry is from explicitly native finite computations. No placeholders or custom axioms are used.
