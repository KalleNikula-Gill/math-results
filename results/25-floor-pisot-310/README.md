# An exact recurrence for the floor Pisot sequence T(3,10)

We prove the proposed order-six linear recurrence for the floor Pisot sequence with initial values $3$ and $10$. Growth bounds and a recurrence for second minors control the error in the nonlinear update.

**Lean status:** The second-minor matrix identity, the exact induction inputs, and the first 1000 floor updates. Uniform propagation and exact rounding for every index are not yet formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied *Math Research – New Results* archive. Not externally refereed; no priority claim is made.

[Paper](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

## Reproduction

The archive supplied the supporting calculations below. They complement the paper rather than replace its unbounded arguments.

- `python3 root_verify.py`
