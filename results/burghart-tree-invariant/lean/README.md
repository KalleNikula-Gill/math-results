# Burghart: equality of the recursively characterized invariant

From this directory with elan installed:

    lake update
    lake exe cache get
    lake env lean Burghart.lean

Lean 4.24.0; mathlib v4.24.0. No native_decide, custom axioms, or placeholders.
The source prints the axioms of the final declaration. The ordered constructors
are representations only: Iso permits independent child swaps at every vertex.
The identical trivariate polynomials are expressed over ℤ[x][y][z].
Connection to the original combinatorial counting definition uses the published
recurrences (Burghart, Lemmas 6–8), not a Lean proof of those lemmas. The
follow-up about the probability distribution is not formalized.

Source: KalleNikula-Gill/math-results,
33dd2566f732f93bb9da36356af17d069bc9d266, results/burghart-tree-invariant/.
