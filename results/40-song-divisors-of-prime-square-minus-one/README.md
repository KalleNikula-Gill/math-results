# A 205-digit prime counterexample to Song's divisor-count conjecture

The 205-digit prime p = 2^347·3^210 + 1 violates Song's conjectured bound: τ(p²−1) = 147,278 = 2·211·349.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [Source data and supplementary computations](supplement/)

This AI-assisted working paper has not been externally refereed and makes no priority claim.

## Reproduce the supplementary computation

From `supplement/`, run `python3 -B verify_counterexample.py` or the independent `python3 -B root_replay.py`.

## Lean verification

**Full disproof using the literal divisor finset.** The declaration `SongDivisorCount.counterexample` verifies the 205-digit input is prime, its square minus one has 147,278 positive divisors, and this cardinality exceeds 518 and has exactly three prime factors with multiplicity. A repeated-squaring implementation is proved equal to ordinary power before applying Mathlib's Lucas theorem.

[Lean source](lean/Verification.lean) · [Axiom report](lean/axioms.txt)

With Lean 4.24.0 installed, replay from `lean/`:

```sh
lake update
lake exe cache get
lake env lean Verification.lean
```

To rebuild the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `paper/`.
