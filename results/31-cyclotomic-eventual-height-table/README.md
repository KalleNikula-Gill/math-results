# The eventual heights of ternary cyclotomic polynomials

All 68 eventual entries of Gallot–Moree–Wilms Table 2 follow from the arrangement proof and the exact finite enumeration in the supplement.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [Source data and supplementary computations](supplement/)

This AI-assisted working paper has not been externally refereed and makes no priority claim.

## Reproduce the supplementary computation

See [replay instructions](supplement/REPLAY.md). The direct C++ reference enumeration was replayed for all 68 entries; the sample arithmetic and cutoffs were independently replayed.

## Lean verification

**Partial: all 68 winning arrangements and cutoff inequalities.** Lean checks all 68 exact sample event sums and the rational distance bounds for rounding each sample to the prime grid. It does not check the exhaustive upper-bound enumeration, the cyclotomic coefficient rule, or the proof that the arrangement captures every prime case.

[Lean source](lean/Verification.lean) · [Axiom report](lean/axioms.txt)

With Lean 4.24.0 installed, replay from `lean/`:

```sh
lean Verification.lean
```

To rebuild the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `paper/`.
