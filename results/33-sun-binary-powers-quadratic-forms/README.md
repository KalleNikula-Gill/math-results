# Simultaneous obstructions to binary-shifted quadratic forms

There are almost X on the logarithmic scale simultaneous exceptions up to X to the four binary-shifted norm families, in the precise lower bound in the paper.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [Source data and supplementary computations](supplement/)

This AI-assisted working paper has not been externally refereed and makes no priority claim.

## Reproduce the supplementary computation

The constructive script in `supplement/` generates and checks congruence certificates. No explicit decimal witness is claimed.

## Lean verification

**Partial: large-exponent local obstruction.** Lean establishes that any representation of a number congruent to 7 mod 8 by either norm with the stated binary shifts forces at least one exponent to be at most 2. It does not formalize the Chebotarev argument, covering construction, or density lower bound.

[Lean source](lean/Verification.lean) · [Axiom report](lean/axioms.txt)

With Lean 4.24.0 installed, replay from `lean/`:

```sh
lean Verification.lean
```

To rebuild the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `paper/`.
