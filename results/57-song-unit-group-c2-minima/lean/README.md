# Lean verification

Partial. Lean checks the two displayed candidate factorizations, feature counts, product lower-bound table for caps two and three, high-cap products, and failure of divisibility. The reduction from unit groups, its squarefreeness conclusion, and proof that these candidates are global minima are not formalized.

Run the standard-library files with the pinned toolchain:

```sh
lean MinimaCertificates.lean
```

Each file prints its theorem dependencies. Finite computations that use `native_decide` rely on Lean’s native compiler trust boundary. No admissions or new project axioms are used.
