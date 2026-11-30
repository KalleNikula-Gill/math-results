# Murthy’s eventual factorial-quotient formula

For every even H ≥ 4, n = 2^(H+1) − 2 has t(n) = n/2, contradicting the prime-threshold formula, and its error is unbounded.

[Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

**Problem source:** Problem associated with [OEIS A096123](https://oeis.org/A096123); see also [A096974](https://oeis.org/A096974).

**Lean status:** Full disproof. Lean proves the exact factorial threshold and arbitrarily large counterexamples to the proposed prime threshold. Lean also proves that the error is unbounded, and checks the million-digit example’s length. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied result package and checked internally; not externally refereed. No priority claim is made.

Run `python3 verify.py` in [supplement](supplement/) for the supplied digit-length and valuation checks.
