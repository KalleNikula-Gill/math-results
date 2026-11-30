# An exact recurrence for the ceiling Pisot sequence L(6,10)

We prove the proposed order-four recurrence for the ceiling Pisot sequence with initial values $6$ and $10$. An affine shift and a recurrence on second minors control the rounding at every index.

**Lean status:** The second-minor matrix identity, the exact induction inputs, and the first 1000 ceiling updates. Uniform propagation and exact rounding for every index are not yet formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied *Math Research – New Results* archive. Not externally refereed; no priority claim is made.

[Paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

## Reproduction

The archive supplied the supporting calculations below. They complement the paper rather than replace its unbounded arguments.

- `python3 root_verify.py`
