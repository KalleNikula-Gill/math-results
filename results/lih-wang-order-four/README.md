# Lih–Wang permanent inequality in order four

**Partial result.** The conjectured inequality holds in order four for all α ∈ [1/2, 1]. The same argument covers the special larger-order cases in the proof. General higher orders remain unresolved here.

**Lean status:** Partial formalization: Lean checks the exact order-four SOS identity, its quartic bound in coordinates, and the reduction for centered matrices conditional on that bound. The coordinate-to-matrix bridge and larger-order extension are not formalized. [Lean source and replay](lean/). AI-assisted working proof; not externally refereed.

Read the [proof](PROOF.md). Run `python3 verify_permanent_order_four.py` to compare all coefficients of the stated sum-of-squares identity.
