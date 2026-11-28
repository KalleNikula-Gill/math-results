# Lean verification: subprime recurrence two-cycles

Source: [PROOF.md](https://github.com/KalleNikula-Gill/math-results/blob/33dd2566f732f93bb9da36356af17d069bc9d266/results/subprime-two-cycles/PROOF.md) and [SECOND-DERIVATION.md](https://github.com/KalleNikula-Gill/math-results/blob/33dd2566f732f93bb9da36356af17d069bc9d266/results/subprime-two-cycles/SECOND-DERIVATION.md).

`SubprimeTwoCycles.lean` implements the signed recurrence over integers. The subprime map divides by the least prime divisor of the absolute value when the absolute value is composite, and is the identity at zero, ±1, and signed primes. Exact period two is a two-step return of the ordered pair which is not a fixed point.

The main theorem, `SubprimeTwoCycles.exactTwoCycle_divisibility`, proves that for any nonzero first coefficient and any signed second coefficient, one term of any exact period-two orbit divides the other. The supporting `twoStep_divisibility` also covers fixed points. The two literal-extension counterexamples are `(c₁,c₂)=(0,1)` and `(0,2)`, each for the ordered pair `(2,3)`. This file does not prove the full zero-first-coefficient classification in the second derivation.

## Reproduce

With [Elan](https://github.com/leanprover/elan) installed, run from this directory:

```sh
lake update
lake exe cache get Mathlib/Data/Int/GCD.lean Mathlib/Data/Nat/Prime/Defs.lean \
  Mathlib/RingTheory/Coprime/Basic.lean Mathlib/Tactic/LinearCombination.lean \
  Mathlib/Tactic/Linarith.lean Mathlib/Tactic/Positivity.lean \
  Mathlib/Tactic/Ring.lean
lake env lean SubprimeTwoCycles.lean
```

The pins are Lean 4.24.0 and Mathlib 4.24.0 at commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The file includes `#print axioms` for the main theorem and both counterexamples.
