# The eventual power conjecture for sums of divisors

No odd positive power of 10,889,449,730,143,129,369,318 is a sum of positive divisors.

[Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

**Problem source:** [OEIS A180460](https://oeis.org/A180460).

**Lean status:** Partial. Checks the order-test inputs, all 64 exponent residue classes, the auxiliary congruences, and the million-digit example’s length. The primality inference and prime-power divisor-sum proof are not Lean-formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied result package and checked internally; not externally refereed. No priority claim is made.

Run `python3 verify.py` in [supplement](supplement/) for the congruences and exact order certificates.
