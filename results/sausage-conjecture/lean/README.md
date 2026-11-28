# Sausage conjecture: selected certified components, not a proof of the conjecture

**Lean:** 4.24.0; mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. From this directory, run:

```sh
lake update
lake exe cache get
lake env lean -DwarningAsError=true Sausage.lean
lake env lean -DwarningAsError=true Radius.lean
```

- `Sausage.exact_table` reconstructs all 21 degree-40 rational slack values (d=5…11; columns 1–3), and proves both inequalities specifying every floor of one million times slack. It uses kernel reduction, not native evaluation. The frequencies in `moment`, binomial transformations in `shift`, and coefficient and T-bound recurrences are given explicitly, not supplied by a Python oracle. `Nat.fast_choose` is mathlib’s descending-factorial formula for the binomial coefficient. The code uses zero-based column labels.
- `Sausage.strict_base` proves each rational slack is strictly positive. The smallest certified floor is 7,222, in d=5, column 3.
- `Sausage.propagation_factor` proves (d+2)/((d−1)(1+w)) ≤ 1 for d≥10, w≥1/3 in any ordered field. `Sausage.parity_extension` proves the two-step induction from the base interval, conditional on the stated step inequality.
- `Sausage.circumradius` (Radius.lean) proves the geometric estimate ρ≥2(n−1)/n for the common **squared** radius of n>0 equidistant points about an origin with all pairwise squared distances ≥4. Uses an ordered field and finitely many coordinates, so applies to Euclidean space. Its proof establishes the coordinate centroid identity.
- Not formalized: Taylor's remainder bound, the probability distribution/integral and its link to rational moments, the dimension-shift integral and stochastic order, or the rest of the geometric argument (Voronoi decomposition, radial/divergence estimates, volume bound and equality classification). These are not axioms of the Lean theorems.

Source: [written proof](https://github.com/KalleNikula-Gill/math-results/blob/main/results/sausage-conjecture/PROOF.md), blob fb4109f0aab811d2e4cb80c7f263dcd58840847f; [certificate](https://github.com/KalleNikula-Gill/math-results/blob/main/results/sausage-conjecture/certify.py), blob 33ab37f4aa616ce99c9d21132d805fa9021ee122.

See verification.txt for the axiom reports. No custom axioms, proof placeholders, or native compiler trust.
