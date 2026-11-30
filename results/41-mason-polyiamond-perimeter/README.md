# Smaller perimeter does not imply more polyiamond tilings

Two 114-triangle boards reverse the conjectured relation between perimeter and tiling count; a separate witness handles outer perimeter.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [Source data and supplementary computations](supplement/)

This AI-assisted working paper has not been externally refereed and makes no priority claim.

## Reproduce the supplementary computation

From `supplement/`, run `python3 -B verify.py` and `python3 -B verify_hole_free.py`. The [wordless board rendering](supplement/boards.svg) is generated from the same coordinates by `render_boards.py`; top is P, bottom is Q.

## Lean verification

**Partial: induced adjacency of both explicit boards and exact arithmetic.** Lean verifies both 114-triangle boards' induced adjacency against the cycles and connector paths, confirms the differing perimeters and evaluates the exact bridge/cycle count formula. The connected-partition formula itself, outer-only examples and hole-free examples are not formalized.

[Lean source](lean/Verification.lean) · [Axiom report](lean/axioms.txt)

With Lean 4.24.0 installed, replay from `lean/`:

```sh
lean Verification.lean
```

To rebuild the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `paper/`.
