# Four disjoint directed cycles: feedback-prefix and incidence calculations

Source: [Two deficient vertices and four disjoint directed cycles](https://github.com/KalleNikula-Gill/math-results/blob/main/results/bermond-thomassen-four-cycles/joint_blockers_proof.txt), particularly sections 3–6.

- `rank_of_subsequence` proves that the greedy rank recurrence bounds every qualifying subsequence. `feedback_row_bound` converts the hypotheses for predecessor counts, earlier cycle vertices and a tagged center into the required row excess.
- `prefix_lower_bound` proves the dynamic program gives a lower bound for **every** abstract legal prefix and available-tag assignment, allowing charge for centers outside the prefix. `feedback_cap` converts a legal prefix, the feedback-set size cap and the total excess inequality into the numerical order cap. The DP covers the two-tag setup used in the proof. It does not infer a legal prefix from a directed graph.
- `cap_table` checks all 480 triples with 88 ≤ n ≤ 119 and 3 ≤ g ≤ m ≤ 7, without assuming that the four candidate caps apply to a particular graph. `tagged_charges`, `diagonal_charges` and `pure_source_charges` verify the listed excess bounds.
- `order_inequality` proves the signed arithmetic behind equation (1), given its two incidence bounds and the injection inequality. `family_cases_four` and `girth_five_family_exclusion` check the numerical overlap constraints, not their derivation from graphs.
- `Incidence.lean` directly proves that a selected local cycle omits a source's predecessor and injects all source-bearing out-neighborhoods into the omitted predecessor incidences.

This is a partial verification, not a Lean theorem of the interval [18,87]. The draw of the feedback sets from McCuaig's theorem, the graph-to-prefix/incidence reductions, the small-order packing argument and the four twenty-vertex SMT exclusions are not formalized here.

The isolated Incidence.lean file proves the local cycle omission implication and its finite incidence count.

Pinned to Lean 4.24.0 and Mathlib f897ebcf72cd16f89ab4577d0c826cd14afaafc7. With elan installed, run from this directory:

    lake update
    lake exe cache get
    lake env lean -DwarningAsError=true Bermond.lean
    lake env lean -DwarningAsError=true Incidence.lean

The audit prints the assumptions. Some exact finite table checks use native evaluation, which trusts Lean's compiler. See verification.txt.
