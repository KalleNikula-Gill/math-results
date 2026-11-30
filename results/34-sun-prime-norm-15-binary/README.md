# Prime counterexamples to a binary-shifted norm conjecture of Sun

Infinitely many primes in the class 7 mod 12 fail the indicated norm representation. An explicit 20-digit prime witnesses the disproof.

- [Manuscript PDF](paper/paper.pdf) and [LaTeX source](paper/paper.tex)
- [Source data and supplementary computations](supplement/)

This AI-assisted working paper has not been externally refereed and makes no priority claim.

## Reproduce the supplementary computation

From `supplement/`, run `python3 -B verify_witness.py` and `python3 -B verify_counterexample.py`.

## Lean verification

**Full explicit disproof; infinitude not formalized.** The declaration `SunPrimeNorm.counterexample` proves the exact 20-digit witness is prime, lies above 7 and in the required residue class, and admits no representation for any natural variables or exponent. It does not formalize the separate asymptotic or infinitude theorem.

[Lean source](lean/Verification.lean) · [Axiom report](lean/axioms.txt)

With Lean 4.24.0 installed, replay from `lean/`:

```sh
lake update
lake exe cache get
lake env lean Verification.lean
```

To rebuild the manuscript, run `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` twice from `paper/`.
