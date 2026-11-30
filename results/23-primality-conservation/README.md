# When a sum of squares can have a prime fourth-power sum

An integer has a nontrivial representation by at least two positive squares whose corresponding fourth powers sum to a prime if and only if it is at least $5$ and coprime to $6$. The construction uses only summands $1$ and $2$.

**Lean status:** All four residue chains, including trial division to the square root for the supplied 68 primes, and the algebra of the two-summand-type construction. The prime-in-progression theorem and end-to-end chain-coverage argument are not yet formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied *Math Research – New Results* archive. Not externally refereed; no priority claim is made.

[Paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

## Reproduction

The archive supplied the supporting calculations below. They complement the paper rather than replace its unbounded arguments.

- `python3 root_verify.py`
