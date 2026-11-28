# Alikhani–Peng: verified partial results

RootedDP.lean starts with vertex types, adjacency, a distinguished root,
and Boolean functions selecting vertices. Domination means membership or
adjacency to a selected vertex. It sums over **all** selections, weighting a
selection by a product with factor x per selected vertex. Specializing to
X in ℕ[X] gives the ordinary domination polynomial by definition.

The join takes the disjoint union of two rooted graphs, inserts an edge
in both directions between their roots, and retains the first root.
`state_join` and `recurrence` prove the transitions from those semantics.
With A = root selected, B = root omitted but covered, C = root requires
a parent, and primes denoting the second graph, the joined triple is

    ( A(A′ + B′ + C′), B(A′ + B′) + CA′, CB′ ).

The singleton has triple (x,0,1); domination is exactly A+B. Thus this
is a proof of the combinatorial computation, not just algebraic identities
about a stipulated recurrence. The proofs apply to arbitrary finite rooted
graphs (and do not require a tree assumption). Repeatedly attaching leaves
at one centre gives the star formula x(1+x)^n+x^n for n ≥ 1 leaves.
`star_unimodal` proves coefficient unimodality of every star K_{1,n},
including the singleton case n=0. For n≥4 the chosen mode is ⌊n/2⌋+1.
This genuinely infinite subfamily does not include arbitrary subdivisions.
The proof handles the one extra coefficient at degree n by proving
binom(n,2) ≥ n+1 for n≥4. Small n are discharged exactly in the kernel.
All eight printed dependency lists contain only propext, Classical.choice
and Quot.sound; the exact check output is in verification.txt.

This is not a verification of the six-leaf skeleton cutoff, enumeration,
the full seven-leaf path-extension family, the eventual bound, or the
all-tree conjecture. The source JavaScript/Python checks are not axioms and
are not invoked.

## Replay
With elan installed, from this directory run:
    lake update
    lake exe cache get
    lake env lean -DwarningAsError=true RootedDP.lean
