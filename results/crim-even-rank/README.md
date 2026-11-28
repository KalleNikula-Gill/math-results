# An exact outcome rule for CRIM

**Lean status:** Lean checks the underlying boundary-word game and proves the even-rank statement for all sizes, via an exact automaton. The manuscript’s closed-form peel-count rule is only partially formalized, and the translation from a separate Ferrers-diagram data type is not formalized. [Lean source and replay](lean/). **Review status:** AI-assisted manuscript; not externally refereed.

[Read the proof](PROOF.md).

The linked CRIM corollaries use this same boundary rule. The [bounded independent check](review_check.py) plays the partition game directly on diagrams in a 10×10 box. It is a cross-check, not the proof.
