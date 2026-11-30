# Lean verification

**Scope:** Exact ordinary-staircase Grundy values for indices 1–9, computed from raw partition moves. The symbolic abstraction, all-perimeter induction, and boundary-word correspondence are not yet formalized.

With Lean 4.24.0 and its standard library, run:

```
lean Certificate.lean
```

Lean prints its dependency report. The finite computation uses `native_decide`, which trusts Lean’s native reduction and compiler. There are no added axioms or admitted proofs.
