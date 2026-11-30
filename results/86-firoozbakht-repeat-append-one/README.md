# A primitive million-digit counterexample to repeat-and-append primality

Firoozbakht's revised conjecture fails, even for a primitive block of exactly one million digits.

[Paper (PDF)](paper/paper.pdf) · [LaTeX](paper/paper.tex)

**Review status:** AI-assisted manuscript adapted from the user-supplied result archive. The source model is not identified in that archive. Not externally refereed.

**Lean status:** The conjecture is formally disproved by the block 109890: every positive repetition with the digit 1 appended has a factorization into factors greater than one. The million-digit block and its primitive period are not formalized. [Lean source and replay](lean/).

**Computation:** From [supplement](supplement/), run `python3 verify.py`.
