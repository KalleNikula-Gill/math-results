# Composite quotients at the minima of A309781

Proves compositeness of a(n)/p−1 for each odd prime divisor p and n > 1; does not establish squarefreeness of a(n).

- [Paper](paper/paper.pdf) and [LaTeX source](paper/paper.tex).
- [Supplement](supplement/) contains the accompanying certificates or computational checks.

The supplied AI-assisted proof was reviewed for mathematical scope and edited for this collection. Not externally refereed; no priority claim is made.

## Lean status

Partial. Lean checks the product-gap argument that turns the witness divisor into a proper divisor, and the two explicit composite quotients at 110. The proof of the minimum at 110, the finite product bounds for 3–4095, and the large-input estimates are not formalized. See [Lean files](lean/).
