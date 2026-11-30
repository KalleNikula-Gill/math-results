# Primitive-root circles on a half interval

Both square-and-linear primitive-root clauses of Sun's Conjecture 3.7 hold with the stated sharp lower thresholds.

[Paper (PDF)](paper/paper.pdf) · [LaTeX](paper/paper.tex)

**Review status:** AI-assisted manuscript adapted from the user-supplied result archive. The source model is not identified in that archive. Not externally refereed.

**Lean status:** The ten cutoff inequalities and the p=13 plus / p=11 minus sharpness computations. The character-sum argument, graph lemma, and larger finite replay are not formalized. [Lean source and replay](lean/).

**Computation:** From [supplement](supplement/), run `python3 verify_unbounded.py; c++ -O3 -std=c++17 -pthread finite_replay.cpp -o /tmp/primitive-circles; /tmp/primitive-circles 33554432 1`.
