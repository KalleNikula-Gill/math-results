# Cami’s Mersenne square-multiplier conjecture

The numbers 264²(2¹²⁷−1)−1, 156²(2⁶⁰⁷−1)−1, and 714²(2¹²⁷⁹−1)−1 are prime. These disprove the three square-multiplier claims, not the standard Riesel condition.

[Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

**Problem source:** Pierre Cami’s September 9, 2004 comment on [OEIS A098472](https://oeis.org/A098472).

**Lean status:** Partial. Checks Lucas–Lehmer residues and all four modular order-test inputs in quadratic algebras. The abstract order-to-primality argument is not Lean-formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied result package and checked internally; not externally refereed. No priority claim is made.

Run `python3 verify.py` and `python3 verify.py square_power_certificate.json` in [supplement](supplement/) for the exact primality certificates.
