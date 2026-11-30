# Equal-area polyiamonds with equal tiling counts and unequal perimeters

Two boards of 56,920,531,564 triangles have equal tiling counts but different perimeters and interior-vertex counts.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [Source data and supplementary computations](supplement/)

This AI-assisted working paper has not been externally refereed and makes no priority claim.

## Reproduce the supplementary computation

From `supplement/`, run `python3 -B build_certificate.py counterpair_large.json`. This independently replays the exact ledger, checks the block tiling counts, and certifies several decimal properties without writing the full count.

## Lean verification

**Partial: 65-block geometry and balanced factor ledger.** Lean checks the 65 blocks' areas, shared edges and interior-vertex counts; verifies that the reported block counts equal their supplied products; balances all exponents and recovers the advertised board statistics and common power product. It does not compute the individual connected-partition counts from the graphs, prove the gluing lemmas, or check the 18.77-billion-digit estimate.

[Lean source](lean/Verification.lean) · [Axiom report](lean/axioms.txt)

With Lean 4.24.0 installed, replay from `lean/`:

```sh
lean Verification.lean
```

To rebuild the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `paper/`.
