# Lean check

Checks all 156 supplied positive paths, verifies the singleton interval, and proves no such path for n = 2, 5, or 11. The quotient lifting and analytic and finite screens are not Lean-formalized.

Use Lean 4.24.0 (see `lean-toolchain`) and run `lean Check.lean` from this directory. This file uses Lean's bundled `Std`, not Mathlib. The [verification transcript](verification.txt) records the axiom report for the checked declarations. Any `Lean.trustCompiler` entry is from explicitly native finite computations. No placeholders or custom axioms are used.
