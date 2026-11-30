# Lean verification

One main claim is formalized: the first term divisible by each prime exists and is that prime, under the explicitly stated hypotheses for the greedy sequence. Lean also checks the first 18 greedy terms, odd-to-odd edges, early prime positions, and the arithmetic parity-count identity. The general index bound for prime terms is not formalized.

Run the standard-library files with the pinned toolchain:

```sh
lean GreedyPrefix.lean
```

For the all-prime first-multiple theorem, run `lake update`, `lake exe cache get`, and `lake env lean FirstPrimeMultiple.lean` in this directory.

Each file prints its theorem dependencies. Finite computations that use `native_decide` rely on Lean’s native compiler trust boundary. No admissions or new project axioms are used.
