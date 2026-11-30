# Lean verification

Partial. The exact-family upper bound is checked over nonnegative real tuples, including the cubic Jensen inequality and both barrier inequalities. The integer witness equation, integrality divisibility, and cubic adjustment identity are checked separately. The main asymptotic and eventual two-integer range are not formalized.

Run the standard-library files with the pinned toolchain:

```sh
lean ExactFamily.lean
```

The other file requires the pinned Mathlib. From this directory, run `lake update`, `lake exe cache get`, then `lake env lean SharpBarrier.lean`.

Each file prints its theorem dependencies. Finite computations that use `native_decide` rely on Lean’s native compiler trust boundary. No admissions or new project axioms are used.
