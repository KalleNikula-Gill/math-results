# Frank’s tetrahedral power-of-two conjecture

For a positive tetrahedral number T, 3T/2+2 is a power of two exactly at T = 4, 20, 84.

[Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

**Problem source:** [OEIS A217482](https://oeis.org/A217482).

**Lean status:** Partial. Checks the 109 odd exponents below 219 and all smaller cubic arguments. The effective logarithmic cutoff and cubic-field reduction are not Lean-formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied result package and checked internally; not externally refereed. No priority claim is made.

Run `python3 verify_certificates.py` in [supplement](supplement/) for the rational enclosures and finite cases.
