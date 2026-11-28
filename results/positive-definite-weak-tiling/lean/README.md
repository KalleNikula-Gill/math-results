# Positive-definite weak tiling: finite cyclic counterexample

Source: [the manuscript](https://github.com/KalleNikula-Gill/math-results/blob/main/results/positive-definite-weak-tiling/PROOF.md). Independent formal proofs targeting Lean and mathlib v4.24.0. Each file is self-contained; check them separately, not by importing both at once. Both files use identical definitions of the mask.

* **PDWeakTiling.lean.** Constructs the 90 distinct CRT residues in `Fin 2700`, the exact gcd weight and its normalization. Proves all translated cover equations, the anchor, pointwise nonnegativity, positive semidefiniteness over every linearly ordered field, real-part Fourier nonnegativity for every cosine/sine pair satisfying the character difference law, and imaginary-part vanishing for every odd sine component. The positive-semidefiniteness proof uses an integer Gram decomposition with eleven nonnegative weights and an exact autocorrelation identity, not a table of asserted DFT values. The general non-tiling proof allows any list of translations: it cannot cover each residue exactly once. Such a list would have 30 elements; each translate has 15 or 45 multiples of four, while the target group has 675.
* **T1.lean.** For every j ≥ 0 the actual integral mask polynomial is not divisible by X^(2^j)+1. The first twelve cases use an integer certificate at X=90; all larger exponents use a single size bound. For any list of prime-power factors given by the explicit prime-power cyclotomic polynomial sum, their evaluation-at-one product is odd, whereas the mask evaluates to 90. This rules out (T1), without needing to find the odd prime-power factors.

## Scope

These are finite cyclic results. Character conclusions use the real/imaginary difference and oddness laws, not mathlib's concrete complex-valued DFT API. The (T1) theorem uses the explicit geometric-series formula for prime-power cyclotomic polynomials, not a rewrite lemma to mathlib's named cyclotomic function. Neither file addresses the real-line interval construction, nonspectrality or Fuglede.

## Reproduction and trust

With elan installed, run from this directory:

    lake update
    lake exe cache get
    lake env lean -DwarningAsError=true PDWeakTiling.lean
    lake env lean -DwarningAsError=true T1.lean

The Gram computation evaluates about 80 million integer products. Large exact finite checks use native_decide and therefore trust Lean's compiler (Lean.trustCompiler and Lean.ofReduceBool). The algebra and general non-tiling and parity arguments are ordinary Lean proofs. See #print axioms at file ends. No sorry, supplied axioms or external certificate files.
