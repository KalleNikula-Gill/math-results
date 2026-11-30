# Lean verification

Partial. Lean checks the arithmetic least-neighbor criterion across consecutive squares and the resulting omitted-parent propagation rule in an abstract greedy walk. The analytic sieve, dispersion and density argument, and global coverage theorem are not formalized.

Run the standard-library files with the pinned toolchain:

```sh
lean GreedyLemmas.lean
```

Each file prints its theorem dependencies. Finite computations that use `native_decide` rely on Lean’s native compiler trust boundary. No admissions or new project axioms are used.
