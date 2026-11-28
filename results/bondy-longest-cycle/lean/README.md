# Bondy's minimum-degree longest-cycle argument: path-chord packing

**Partial formalization, not a proof of the conjecture.** The Lean theorem
`BondyPacking.graph_path_excess_le` verifies the entire path-chord packing
lemma of the campaign's independent mathematical proof. The conjecture and
this argument should not be conflated with Bondy's stronger Ore-type
conjecture. An earlier distinct Lean-checked candidate was published by
[Lech Mazur](https://www.proofatlas.ai/research/bondy-longest-cycle-proof/).

For any simple path on p vertices in an undirected loopless graph in which
every simple cycle has at most s vertices (s ≥ 2), write d(i) for the number
of neighbors of path vertex i among *all* path vertices. Lean proves

    ∑ᵢ max(0, d(i) − s + 1) ≤ max(0, 2p − s − 2).

No assumption that the path is longest is required. Simple cycles are stated
directly as injective cyclically adjacent vertex sequences.
`graph_path_excess_le` builds the cycles for a single long chord and for crossed
chords, proving injectivity from disjoint path segments. `path_excess_le`
then chooses the extremal contacts and constructs the disjoint integer
intervals. It proves separation, container membership, and the cardinality
bound; interval separation is not assumed. Two additional results are checked: `attachment_spacing` deduces the total
rim-length bound from the local pairwise detour inequalities on adjacent
attachment sets (using their extremal labels), and `degree_contradiction`
derives False from the endpoint-degree, size, incidence, and attachment
bounds by integer arithmetic. The graph-level proofs of the local rim
detours and endpoint-leg estimates, the outside-cycle domination input,
and full assembly of the theorem remain unformalized here.

Lean 4.24.0. To reproduce with the sibling prebuilt mathlib checkout, in
`../toolchain/mathlib` run with the sibling lean binary directory on PATH:

    lake env lean -DwarningAsError=true ../../bondy/BondyPacking.lean

All four printed dependency lists consist only of propext, Classical.choice and
Quot.sound. No custom axioms or proof placeholders.
