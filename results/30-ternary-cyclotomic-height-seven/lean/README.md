# Lean verification

**Scope:** The large-index witness arithmetic, including modular prime-certificate conditions and the exact coefficient evaluation from the paper’s binary-coordinate formula. The cyclotomic identity, primality implication and general height theorems are not yet formalized.

With Lean 4.24.0 and its standard library, run:

```
lean Certificate.lean
```

Lean prints its dependency report. The finite computation uses `native_decide`, which trusts Lean’s native reduction and compiler. There are no added axioms or admitted proofs.
