# Ternary cyclotomic height when q is minus two modulo p

Let $p<q$ be odd primes with $q\equiv-2\pmod p$. The maximum height of $\Phi_{pqr}$ over primes $r>q$ is $(p+1)/2$. This covers $q\le p^2/2$, resolving the remaining range in Question 49 of Gallot, Moree and Wilms.

**Lean status:** The large-index witness arithmetic, including modular prime-certificate conditions and the exact coefficient evaluation from the paper’s binary-coordinate formula. The cyclotomic identity, primality implication and general height theorem are not yet formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied *Math Research – New Results* archive. Not externally refereed; no priority claim is made.

[Paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

## Reproduction

The archive supplied the supporting calculations below. They complement the paper rather than replace its unbounded arguments.

- `python3 root_checker.py`
- `python3 verify.py`
