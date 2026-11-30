# The square-root law for the absolute three-term recurrence

After dividing the seed by its gcd, the outer-difference parity determines eventual period two versus exact shifted square-root growth of the running maximum.

[Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

**Problem source:** [OEIS A077653](https://oeis.org/A077653) and [A077623](https://oeis.org/A077623).

**Lean status:** Partial. Checks the period-two branch, the two-step and reduced-step identities, strict descent arithmetic, and parity invariance. The full eventual classification and running-maximum asymptotic are not Lean-formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied result package and checked internally; not externally refereed. No priority claim is made.

Run `python3 root_verify.py` in [supplement](supplement/) for the exact sample orbits.
