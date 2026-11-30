# Sun’s square-minus-successor coprime cycles

A cyclic permutation from 0 to n with every i² minus its successor coprime to n²−1 exists exactly outside n = 4.

[Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

**Problem source:** Companion conjecture in [OEIS A229130](https://oeis.org/A229130).

**Lean status:** Partial. Checks all 158 supplied positive paths, verifies the singleton interval, and proves no such path for n = 4. The quotient lifting and analytic and finite screens are not Lean-formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied result package and checked internally; not externally refereed. No priority claim is made.

Run `bash replay.sh` in [supplement](supplement/) for the analytic table, the finite screen through ten million, and the exceptional paths. Requires Python 3 and a C++17 compiler.
