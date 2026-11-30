# Largest entries in cube-sum tuples

Proves the full stated asymptotic, the eventual two-integer range, and the displayed infinite exact-maxima family.

- [Paper](paper/paper.pdf) and [LaTeX source](paper/paper.tex).
- [Supplement](supplement/) contains the accompanying certificates or computational checks.

The supplied AI-assisted proof was reviewed for mathematical scope and edited for this collection. Not externally refereed; no priority claim is made.

## Lean status

Partial. The exact-family upper bound is checked over nonnegative real tuples, including the cubic Jensen inequality and both barrier inequalities. The integer witness equation, integrality divisibility, and cubic adjustment identity are checked separately. The main asymptotic and eventual two-integer range are not formalized. See [Lean files](lean/).
