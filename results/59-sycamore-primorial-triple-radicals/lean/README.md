# Lean verification

Partial. Lean checks that a least-unused step cannot skip a level when the complementary primorial quotient is fresh and eligible and the proposed term has an additional factor, and checks the bound when the quotient divides the target primorial. The support and global coverage arguments are not formalized.

Run the standard-library files with the pinned toolchain:

```sh
lean RecordStep.lean
```

Each file prints its theorem dependencies. Finite computations that use `native_decide` rely on Lean’s native compiler trust boundary. No admissions or new project axioms are used.
