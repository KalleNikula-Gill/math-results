# Lean verification

**Scope:** All small padded-staircase cases (indices 1–7), computed from raw partition moves. The uniform reductions to the companion all-perimeter game lemmas are not yet formalized.

With Lean 4.24.0 and its standard library, run:

```
lean Certificate.lean
```

Lean prints its dependency report. The finite computation uses `native_decide`, which trusts Lean’s native reduction and compiler. There are no added axioms or admitted proofs.
