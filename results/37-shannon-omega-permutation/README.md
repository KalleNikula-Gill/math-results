# Density-one fixed points in Shannon's prime-factor permutation

Shannon's greedy prime-factor permutation has fixed points of natural density one, rather than only the eight listed fixed points.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [Source data and supplementary computations](supplement/)

This AI-assisted working paper has not been externally refereed and makes no priority claim.

## Reproduce the supplementary computation

From `supplement/`, build `independent_scan.cpp` with C++17 and run it with arguments `70000000 60000000`. The scan through 60 million was independently replayed; it is context, not required by the density-one proof.

## Lean verification

**Partial: greedy three-skip lemma.** Lean proves the general greedy-order fact that three unused smaller values of distinct colors cannot all be skipped when exactly two colors are forbidden. This is the local step bounding the leftover count of a good block. The backlog argument and asymptotic prime-factor analysis are not formalized.

[Lean source](lean/Verification.lean) · [Axiom report](lean/axioms.txt)

With Lean 4.24.0 installed, replay from `lean/`:

```sh
lean Verification.lean
```

To rebuild the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `paper/`.
