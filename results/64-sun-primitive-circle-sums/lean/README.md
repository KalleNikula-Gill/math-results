# Lean verification

Partial. Lean checks every explicit adjacent-sum cycle for prime moduli 23 through 500 and the two numerical cutoff inequalities. The analytic bridge and larger cycle search are not formalized. Both C++ screens through 50,000,000 and all four exact large-exception verification shards were independently rerun, matching the supplied certificates.

Run the standard-library files with the pinned toolchain:

```sh
lean SmallCycles.lean
```

Each file prints its theorem dependencies. Finite computations that use `native_decide` rely on Lean’s native compiler trust boundary. No admissions or new project axioms are used.
