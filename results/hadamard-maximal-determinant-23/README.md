# Hadamard maximal determinant: order 23

**Partial result.** For 23 by 23 sign matrices the maximum of |det M| / 2²² is at least 662,671,875 and at most 689,999,999. The lower bound is witnessed by an explicit matrix. The exact maximum remains unresolved here.

**Lean status:** Partial formalization: Lean checks the exact normalized determinant 662,671,875 of the explicit sign matrix. The upper bound and maximality are not formalized. [Lean source and replay](lean/). AI-assisted computer-assisted working proof; not externally refereed.

See [proof and replay commands](PROOF.md). The supplied witness can be verified with Python 3.10+ via `python3 order23_witness.py`. The upper-bound check requires a C++17 compiler and GMP; the full computation is long.
