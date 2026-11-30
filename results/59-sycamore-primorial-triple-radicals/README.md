# Primorial coverage in the Sycamore–De Vlieger sequence

Proves primorial coverage from 6 onward, not the separate vertex-coverage conjecture.

- [Paper](paper/paper.pdf) and [LaTeX source](paper/paper.tex).
- [Supplement](supplement/) contains the accompanying certificates or computational checks.

The supplied AI-assisted proof was reviewed for mathematical scope and edited for this collection. Not externally refereed; no priority claim is made.

## Lean status

Partial. Lean checks that a least-unused step cannot skip a level when the complementary primorial quotient is fresh and eligible and the proposed term has an additional factor, and checks the bound when the quotient divides the target primorial. The support and global coverage arguments are not formalized. See [Lean files](lean/).
