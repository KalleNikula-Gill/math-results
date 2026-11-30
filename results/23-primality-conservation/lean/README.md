# Lean verification

**Scope:** All four residue chains, including trial division to the square root for the supplied 68 primes, and the algebra of the two-summand-type construction. The prime-in-progression theorem and end-to-end chain-coverage argument are not yet formalized.

With Lean 4.24.0 and its standard library, run:

```
lean Certificate.lean
```

Lean prints its dependency report. The finite computation uses `native_decide`, which trusts Lean’s native reduction and compiler. There are no added axioms or admitted proofs.
