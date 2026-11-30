# An odd-prime carry in the final two digits

For every integer $N>78$, the sum of the final two base-$p$ digits of $N$ is at least $p$ for some odd prime $p$. An explicit estimate for the Chebyshev function and a finite sieve cover the full range.

**Lean status:** Both complete finite tiers (the direct digit checks and all square-root bins), as well as failure at 78, checked by the implemented sieve. Sieve correctness, the interval reduction and the explicit analytic estimate are not yet formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied *Math Research – New Results* archive. Not externally refereed; no priority claim is made.

[Paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

## Reproduction

The archive supplied the supporting calculations below. They complement the paper rather than replace its unbounded arguments.

- `python3 verify_finite.py`
- `python3 verify_full_cutoff.py`
