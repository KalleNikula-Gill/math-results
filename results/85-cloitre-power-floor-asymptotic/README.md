# A half-logarithmic correction for a ratio of two floors

Cloitre's little-oh estimate fails; the error divided by log n has lower limit one half and converges to one half in density.

[Paper (PDF)](paper/paper.pdf) · [LaTeX](paper/paper.tex)

**Review status:** AI-assisted manuscript adapted from the user-supplied result archive. The source model is not identified in that archive. Not externally refereed.

**Lean status:** The lower-floor divisibility lemma and exact least crossing at n=709. No logarithmic threshold or density-one theorem in Lean. [Lean source and replay](lean/).

**Computation:** From [supplement](supplement/), run `python3 verify.py; python3 verify_least.py`.
