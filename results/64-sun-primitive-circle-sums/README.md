# Circles of squares with primitive-root adjacent sums

Adjacent sums only. The separate directed-difference claim is not addressed. The proof uses exact finite coverage after its large-prime bound.

- [Paper](paper/paper.pdf) and [LaTeX source](paper/paper.tex).
- [Supplement](supplement/) contains the accompanying certificates or computational checks.

The supplied AI-assisted proof was reviewed for mathematical scope and edited for this collection. Not externally refereed; no priority claim is made.

## Lean status

Partial. Lean checks every explicit adjacent-sum cycle for prime moduli 23 through 500 and the two numerical cutoff inequalities. The analytic bridge and larger cycle search are not formalized. Both C++ screens through 50,000,000 and all four exact large-exception verification shards were independently rerun, matching the supplied certificates. See [Lean files](lean/).
