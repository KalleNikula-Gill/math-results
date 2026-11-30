# Prime minima for products along arithmetic progressions

Murthy's conjecture (2) fails. The (n=12) value was already in the original OEIS data; the manuscript verifies its exact minimum and gives additional examples attained at steps 2 and 3.

[Paper (PDF)](paper/paper.pdf) · [LaTeX](paper/paper.tex)

**Review status:** AI-assisted manuscript adapted from the user-supplied result archive. The source model is not identified in that archive. Not externally refereed.

**Lean status:** The full quantified n=12 minimum, primality, and uniqueness theorem. The n=24, 33, 39, 51, and 52 calculations are not formalized. [Lean source and replay](lean/).

**Computation:** From [supplement](supplement/), run `python3 verify_disproof.py; python3 verify_twin.py`.
