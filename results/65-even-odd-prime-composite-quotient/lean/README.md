# Lean verification

Partial. Lean checks the product-gap argument that turns the witness divisor into a proper divisor, and the two explicit composite quotients at 110. The proof of the minimum at 110, the finite product bounds for 3–4095, and the large-input estimates are not formalized.

Run the standard-library files with the pinned toolchain:

```sh
lean Quotient.lean
```

Each file prints its theorem dependencies. Finite computations that use `native_decide` rely on Lean’s native compiler trust boundary. No admissions or new project axioms are used.
