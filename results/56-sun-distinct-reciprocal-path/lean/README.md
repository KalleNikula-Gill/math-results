# Lean verification

Partial. The 194 explicit paths for lengths 6 through 199, their exact rational sums, distinct products and initial entries, and the one-step telescoping identity are checked. The all-large-length construction and Pell argument are not formalized.

Run the standard-library files with the pinned toolchain:

```sh
lean FinitePaths.lean
```

Each file prints its theorem dependencies. Finite computations that use `native_decide` rely on Lean’s native compiler trust boundary. No admissions or new project axioms are used.
