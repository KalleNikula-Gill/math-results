# Order-23 sign determinant: Lean verification of the witness

`Hadamard23.lean` formalizes the lower-bound witness from
[`order23_witness.py`](https://github.com/KalleNikula-Gill/math-results/blob/262d6d7b2618dc0384ea79d0d7b540c9d2626e31/results/hadamard-maximal-determinant-23/order23_witness.py) in the public reference
(commit `262d6d7b2618dc0384ea79d0d7b540c9d2626e31`). In particular:

- `Hadamard23.witness_sign`: each entry is −1 or +1.
- `Hadamard23.witness_det`: the determinant is `2^22 * 662671875` over the integers.
- `Hadamard23.witness_det_normalized` and `Hadamard23.exists_sign_witness` state the corresponding normalized determinant and existence claim.

The calculation uses an even row permutation and integer triangular matrices `L`
and `U` with `L * (permuted witness) = U`. Lean checks each matrix entry of
this product, that each factor has the required triangular shape, both diagonal
products, and the sign of the permutation. The proof then uses the determinant
product rule and cancels the nonzero determinant of `L`. The arithmetic decisions
use kernel reduction, not native decision axioms. `generate.py` is not part of
the trusted verification; it only produces the literal candidate matrices.

This proves a lower bound, not maximality. No conditional upper bound or
enumeration in the reference is verified here.

## Replay

Use elan and the pinned Lean and Mathlib versions. From this directory:

    lake update
    lake exe cache get
    lake env lean -j1 -s131072 -DwarningAsError=true Hadamard23.lean

To regenerate (optional):

```bash
python3 generate.py /path/to/order23_witness.py Hadamard23.lean
```
