# Bounded differences of two sums of rational fourth powers

Every positive rational n is a difference of two sums of nonnegative rational fourth powers, with the subtracted sum strictly smaller than n/4.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [Source data and supplementary computations](supplement/)

This AI-assisted working paper has not been externally refereed and makes no priority claim.

## Reproduce the supplementary computation

From `supplement/`, run `python3 -B verify.py`.

## Lean verification

**Full main theorem: positive rational inputs and bound n/4.** The declaration `SunFourthPowers.bounded_fourth_powers` proves the claimed existence of four nonnegative rationals and the strict bound for every positive rational input. The exact-selector implementation and integer-denominator corollary are separate.

[Lean source](lean/Verification.lean) · [Axiom report](lean/axioms.txt)

With Lean 4.24.0 installed, replay from `lean/`:

```sh
lake update
lake exe cache get
lake env lean Verification.lean
```

To rebuild the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `paper/`.
