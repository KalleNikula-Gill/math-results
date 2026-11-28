# Pittel: second-moment counting identity and conditional divergence

**Partial verification.** This formalizes part of §4 of the [second derivation](https://github.com/KalleNikula-Gill/math-results/blob/33dd2566f732f93bb9da36356af17d069bc9d266/results/pittel-second-moment/SECOND-DERIVATION.md), not an unconditional disproof for the random stable matching model.

- `moment_ratio`: for arbitrary finite profile and candidate spaces, weighted expectation, and a Boolean stability test, let S count stable candidates. If each candidate has the same stability mass and the same weighted joint moment with S, then E[S²]/E[S]² = (E[1_A S]/P(A))/E[S], where A is the event that a designated candidate is stable. The inner quotient is the usual conditional mean when the weights form a probability law and P(A)>0. The equality follows by expanding and interchanging finite sums. Candidate symmetry is an explicit hypothesis; the matching model is not encoded.
- `factorialProduct`: if 0<n and m≤n, the product of (n−j)/(n+j) over 0≤j<m is at least 1−m²/n. In particular it is at least 1/2 if m²≤n/2. This is an elementary uniform bound on a smaller constant-times-square-root cutoff than in the source.
- `ratio_lower`: under E[S]≤CR, E[S|A]≥c min(R²,n), the exact ratio identity, and positivity, E[S²]/E[S]² ≥ (c/C) min(R,n/R).
- `ratio_diverges`: these hypotheses holding eventually, and R and n/R both tending to +∞, imply that for every real threshold the moment ratio stays above it for all sufficiently large n.

The model-specific integral estimates, oriented-pair enumeration, reduction from the rounded cutoff to the stated lower bound, and the growth of the specific logarithmic scales from d=o(n) are not verified here.

## Replay

Lean 4.24.0; mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` (pinned in lakefile.toml). With Elan and this folder as the working directory:

```sh
lake update
lake exe cache get Mathlib/Algebra/BigOperators/Ring/Finset.lean Mathlib/Data/Real/Basic.lean Mathlib/Algebra/Order/Field/Basic.lean Mathlib/Tactic/Linarith.lean Mathlib/Tactic/Ring.lean Mathlib/Tactic/Positivity.lean
lake env lean -DwarningAsError=true PittelMoments.lean
```

See `verification.txt` for its output. The main declarations report only propext, Classical.choice, and Quot.sound.
