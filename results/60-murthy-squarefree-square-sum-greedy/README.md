# The squarefree square-sum greedy walk

Every squarefree integer greater than one occurs. The proof uses Siegel–Walfisz and is not based on a replay of a finite walk.

- [Paper](paper/paper.pdf) and [LaTeX source](paper/paper.tex).
- [Supplement](supplement/) contains the accompanying certificates or computational checks.

The supplied AI-assisted proof was reviewed for mathematical scope and edited for this collection. Not externally refereed; no priority claim is made.

## Lean status

Partial. Lean checks the arithmetic least-neighbor criterion across consecutive squares and the resulting omitted-parent propagation rule in an abstract greedy walk. The analytic sieve, dispersion and density argument, and global coverage theorem are not formalized. See [Lean files](lean/).
