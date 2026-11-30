# Prime positions in Sloane's coprime greedy sequence

Proves conjectures 2 and 3 (and that the sequence is a permutation); conjecture 1 is not addressed.

- [Paper](paper/paper.pdf) and [LaTeX source](paper/paper.tex).
- [Supplement](supplement/) contains the accompanying certificates or computational checks.

The supplied AI-assisted proof was reviewed for mathematical scope and edited for this collection. Not externally refereed; no priority claim is made.

## Lean status

One main claim is formalized: the first term divisible by each prime exists and is that prime, under the explicitly stated hypotheses for the greedy sequence. Lean also checks the first 18 greedy terms, odd-to-odd edges, early prime positions, and the arithmetic parity-count identity. The general index bound for prime terms is not formalized. See [Lean files](lean/).
