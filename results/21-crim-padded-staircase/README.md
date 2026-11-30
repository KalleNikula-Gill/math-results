# Grundy values of padded staircases in CRIM

We classify the normal-play Grundy value of the padded staircase $[n,n,n-1,\dots,1]$ for every positive integer $n$. The proof uses boundary-word results for ordinary staircases and calculates the remaining short cases directly.

**Lean status:** All small padded-staircase cases (indices 1–7), computed from raw partition moves. The uniform reductions to the companion all-perimeter game lemmas are not yet formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied *Math Research – New Results* archive. Not externally refereed; no priority claim is made.

[Paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

## Reproduction

The archive supplied the supporting calculations below. They complement the paper rather than replace its unbounded arguments.

- `python3 check.py`
