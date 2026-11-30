# Lean verification

Full at the published counterexample modulus. Lean checks that 71 is prime, bounds the unbounded candidate inputs, and verifies that no eligible prime of the required form is a primitive root. This does not formalize the weaker nonresidue condition.

Run the standard-library files with the pinned toolchain:

```sh
lean Counterexample.lean
```

Each file prints its theorem dependencies. Finite computations that use `native_decide` rely on Lean’s native compiler trust boundary. No admissions or new project axioms are used.
