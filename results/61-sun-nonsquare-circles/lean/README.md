# Lean verification

Partial. Lean checks the order-13 nonsquare-difference witness and verifies that no ordering of the six square residues has six distinct nonsquare differences. The all-field theorem is not formalized.

Run the standard-library files with the pinned toolchain:

```sh
lean Order13.lean
```

Each file prints its theorem dependencies. Finite computations that use `native_decide` rely on Lean’s native compiler trust boundary. No admissions or new project axioms are used.
