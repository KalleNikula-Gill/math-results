# Lean verification

**Scope:** Both complete finite tiers (the direct digit checks and all square-root bins), as well as failure at 78, checked by the implemented sieve. Sieve correctness, the interval reduction and the explicit analytic estimate are not yet formalized.

With Lean 4.24.0 and its standard library, run:

```
lean Certificate.lean
```

Lean prints its dependency report. The finite computation uses `native_decide`, which trusts Lean’s native reduction and compiler. There are no added axioms or admitted proofs.
