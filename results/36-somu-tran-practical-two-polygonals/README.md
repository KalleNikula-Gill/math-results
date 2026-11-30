# Every positive integer is a practical number plus two polygonal numbers of six specified orders

Somu and Tran's Conjecture 14 holds for all positive integers and all six listed polygonal orders.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [Source data and supplementary computations](supplement/)

This AI-assisted working paper has not been externally refereed and makes no priority claim.

## Reproduce the supplementary computation

From `supplement/`, run `python3 -B verify.py` or compile `independent_finite.cpp` with C++20 and execute it. The Python modular-window verifier was independently replayed.

## Lean verification

**Partial: both modulo-17 digit tables.** Lean checks both 17-row lifting tables, including the digit-norm bounds and full residue coverage in every row. The practical-number bridge, infinite lifting ladder, and remaining finite ranges are checked separately in the mathematical argument and supplementary programs.

[Lean source](lean/Verification.lean) · [Axiom report](lean/axioms.txt)

With Lean 4.24.0 installed, replay from `lean/`:

```sh
lean Verification.lean
```

To rebuild the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `paper/`.
