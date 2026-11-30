# Lean verification

**Scope:** The second-minor matrix identity, the exact induction inputs, and the first 1000 ceiling updates. Uniform propagation and exact rounding for every index are not yet formalized.

With Lean 4.24.0 and its standard library, run:

```
lean Certificate.lean
```

Lean prints its dependency report. The finite computation uses `native_decide`, which trusts Lean’s native reduction and compiler. There are no added axioms or admitted proofs.
