# Lean check

Checks the order-test inputs, all 64 exponent residue classes, the auxiliary congruences, and the million-digit example’s length. The primality inference and prime-power divisor-sum proof are not Lean-formalized.

Use Lean 4.24.0 (see `lean-toolchain`) and run `lean Check.lean` from this directory. This file uses Lean's bundled `Std`, not Mathlib. The [verification transcript](verification.txt) records the axiom report for the checked declarations. Any `Lean.trustCompiler` entry is from explicitly native finite computations. No placeholders or custom axioms are used.
