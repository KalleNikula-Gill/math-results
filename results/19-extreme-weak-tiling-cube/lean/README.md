# Lean verification

**Scope:** The full discrete half-grid model is Lean-checked: all covering equations, the nonperiodic rigidity of arbitrary real weights on the support, and an extreme fractional weak complement in that model. The passage between half-grid cell sums and the continuous convolution of measures is in the paper and is not yet formalized.

Replay with the pinned Lean 4.24.0 and Mathlib versions:

```sh
lake update
lake exe cache get
lake env lean Certificate.lean
```

The finite construction uses `native_decide` and the resulting compiler trust assumptions are listed in AXIOMS.txt. Nonperiodic rigidity and discrete extremality require no native evaluation.
