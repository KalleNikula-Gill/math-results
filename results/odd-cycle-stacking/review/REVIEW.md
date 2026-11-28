# Independent replay of the arithmetic checks

The archived proof and original replay are unchanged. These checks offer independent alternatives to the Z3 calls used in the archived adjacent-purse and finite-price checks. They do not use Lean.

Run these from a checkout of the result, with Python assertions enabled:

```sh
python3 path/to/check_adjacent_exact.py math_research
python3 path/to/check_price_exclusions_exact.py math_research
```

The adjacent-purse checker reads the archived encodings, splits the integer variables by residues modulo three and the two orderings of the purses, expands the small disjunctions, and proves each branch inconsistent by integer-safe Fourier–Motzkin elimination. Rounding an inequality floor after dividing all coefficients by their gcd is valid because the variables remaining after projection are integers.

The finite-price checker requires NumPy and SciPy to *propose* nonnegative dual weights. Every accepted exclusion is rechecked with Python integers: for the regenerated rows `Ax <= b`, `x >= 0`, and `sum(x) = S`, the verifier requires an exact nonnegative integer multiplier `y` satisfying `S * min(yᵀA) > yᵀb`. A numerical result alone never certifies a cell. Any cell lacking a certificate is subdivided using the archived procedure. The archived output label `sat` in this alternative means an intermediate cell was not excluded and had to be split; it need not mean a feasible configuration exists.
