# Cloitre’s largest-prime-factor walk

For every seed, the largest-prime-factor recurrence eventually follows an exact shifted nearest-prime law. Cloitre’s logarithmic error conjecture is false, but the prime-hit infinitude conjecture is true.

[Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

**Problem source:** Benoit Cloitre’s June 4, 2003 conjectures in [OEIS A076973](https://oeis.org/A076973) and [A083370](https://oeis.org/A083370).

**Lean status:** Partial. Proves the prime-switch residual monotonicity inequality, the equality condition, and the algebraic prime-hit criterion. Checks the seed-two initial switch. Stabilization and the consequences from prime-gap theorems are not Lean-formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied result package and checked internally; not externally refereed. No priority claim is made.

Run `python3 verify.py` in [supplement](supplement/) for the arithmetic checks on the large-index examples.
