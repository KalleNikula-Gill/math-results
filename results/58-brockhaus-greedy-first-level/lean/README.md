# Lean verification

Partial. Lean checks the total weight, unique terminal maximum, and first-hit formula within the plateau substitution model. The derivation of that model from the original greedy recurrence is not formalized.

Run the standard-library files with the pinned toolchain:

```sh
lean Substitution.lean
```

Each file prints its theorem dependencies. Finite computations that use `native_decide` rely on Lean’s native compiler trust boundary. No admissions or new project axioms are used.
