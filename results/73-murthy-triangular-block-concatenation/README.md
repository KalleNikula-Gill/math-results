# Murthy’s triangular-block concatenation conjecture

For every positive n, the n integers between successive triangular numbers (excluding the first, including the second) can be concatenated in an order divisible by n.

[Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

**Problem source:** [OEIS A096135](https://oeis.org/A096135).

**Lean status:** Partial. Checks the 24 explicit exceptional concatenations, including the token permutations. The uniform additive-combinatorics argument is not Lean-formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied result package and checked internally; not externally refereed. No priority claim is made.

Run `python3 verify_small.py` in [supplement](supplement/) for the explicit rows.
