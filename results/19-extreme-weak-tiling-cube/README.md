# An extreme fractional weak tiling of the unit cube

An explicit fractional weak complement tiling of the three-dimensional unit cube is extreme even among nonperiodic decompositions. This answers a question of Kolountzakis, Lev and Matolcsi.

**Lean status:** The full discrete half-grid model is Lean-checked: all covering equations, the nonperiodic rigidity of arbitrary real weights on the support, and an extreme fractional weak complement in that model. The passage between half-grid cell sums and the continuous convolution of measures is in the paper and is not yet formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied *Math Research – New Results* archive. Not externally refereed; no priority claim is made.

[Paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

## Reproduction

The archive supplied the supporting calculations below. They complement the paper rather than replace its unbounded arguments.

- `python3 verify_3d_cube.py`
- `python3 audit_anchored_3d.py`
