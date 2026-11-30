# Sun’s primitive-root circle conjecture: adjacent differences

For every prime p > 13, the nonzero squares can be arranged in a circle with every oriented adjacent difference primitive.

[Paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex)

**Problem source:** Conjecture 3.6, difference clause, in Sun’s [Some new problems in additive combinatorics](https://arxiv.org/pdf/1309.1679v9#page=11), dated September 11, 2013.

**Lean status:** Partial. Checks explicit circles for every eligible prime through 500; the character-sum, cycle-insertion, and remaining finite arguments are not Lean-formalized. [Lean source and replay](lean/).

**Review status:** AI-assisted manuscript adapted from the supplied result package and checked internally; not externally refereed. No priority claim is made.

See the [supplement](supplement/) for the screen, input lists, cycle builders, and audit. The verifier generates the larger circles rather than relying on digests alone.
