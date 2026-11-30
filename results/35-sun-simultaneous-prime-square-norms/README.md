# Simultaneous prime-square obstructions to quadratic-form representations

Infinitely many prime squares fail all fourteen stated representations, simultaneously disproving six stated Sun conjectures.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [Source data and supplementary computations](supplement/)

This AI-assisted working paper has not been externally refereed and makes no priority claim.

## Reproduce the supplementary computation

The [second derivation](supplement/SECOND-DERIVATION.md) gives an additional treatment of the local obstruction method.

## Lean verification

**Partial: a general inert-prime obstruction.** Lean proves the conditional local obstruction for any prime and quadratic norm: a nonsquare negative coefficient and an exact-first-power divisibility condition rule out the shifted square. It does not formalize prime supply, the exponent covering or the Linnik argument.

[Lean source](lean/Verification.lean) · [Axiom report](lean/axioms.txt)

With Lean 4.24.0 installed, replay from `lean/`:

```sh
lake update
lake exe cache get
lake env lean Verification.lean
```

To rebuild the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `paper/`.
