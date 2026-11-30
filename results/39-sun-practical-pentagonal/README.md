# A practical number plus a generalized pentagonal number

Every positive integer is a practical number plus a generalized pentagonal number, proving Sun's A336431 Conjecture 2 only.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [Source data and supplementary computations](supplement/)

This AI-assisted working paper has not been externally refereed and makes no priority claim.

## Reproduce the supplementary computation

From `supplement/`, run `python3 -B construct.py` to construct and test representations.

## Lean verification

**Partial: pentagonal identity and an arbitrary 2-adic root-lift step.** Lean proves the algebraic pentagonal-square identity and a general lemma that an odd square root modulo 8m has a lift modulo 16m by translating by 4m when needed. It does not formalize the choice of scale, the practical remainder, or the universal representation theorem.

[Lean source](lean/Verification.lean) · [Axiom report](lean/axioms.txt)

With Lean 4.24.0 installed, replay from `lean/`:

```sh
lean Verification.lean
```

To rebuild the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `paper/`.
