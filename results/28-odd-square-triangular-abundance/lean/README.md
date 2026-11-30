# Lean verification

**Scope:** The Pell identity exhibits a square-triangular value at every index; all 25 stated prime powers provably divide the recurrence term at index 51,975, and Lean checks the resulting strict arithmetic abundance inequality. The divisor-sum correspondence and the unboundedness argument are not yet formalized.

With Lean 4.24.0 and its standard library, run:

```
lean Certificate.lean
```

Lean prints its dependency report. The finite computation uses `native_decide`, which trusts Lean’s native reduction and compiler. There are no added axioms or admitted proofs.
