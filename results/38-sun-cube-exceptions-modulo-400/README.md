# Four progressions of exceptions to a cube-representation conjecture

Four classes mod 400 give infinitely many cube exceptions to Sun's representation, with lower density 1/100 among integer roots.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [Source data and supplementary computations](supplement/)

This AI-assisted working paper has not been externally refereed and makes no priority claim.

## Reproduce the supplementary computation

From `supplement/`, run `python3 -B verify.py` for the modular arithmetic and large prime-root certificates.

## Lean verification

**Full infinitude theorem; density and primality extras not formalized.** Lean proves the nonrepresentation over all four residue classes, for all nonnegative integer variables and exponents, and gives arbitrarily large exceptions. Relative density among prime roots and the supplementary large primality examples are not formalized.

[Lean source](lean/Verification.lean) · [Axiom report](lean/axioms.txt)

With Lean 4.24.0 installed, replay from `lean/`:

```sh
lean Verification.lean
```

To rebuild the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `paper/`.
