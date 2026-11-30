# A counterexample to the quartic–quadratic primitive-root conjecture

Disproves the primitive-root clause at p = 71, not the weaker quadratic-nonresidue clause.

- [Paper](paper/paper.pdf) and [LaTeX source](paper/paper.tex).
- [Supplement](supplement/) contains the accompanying certificates or computational checks.

The supplied AI-assisted proof was reviewed for mathematical scope and edited for this collection. Not externally refereed; no priority claim is made.

## Lean status

Full at the published counterexample modulus. Lean checks that 71 is prime, bounds the unbounded candidate inputs, and verifies that no eligible prime of the required form is a primitive root. This does not formalize the weaker nonresidue condition. See [Lean files](lean/).
