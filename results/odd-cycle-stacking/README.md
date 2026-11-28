# Stacking on odd cycles: proof and reproducibility files

**Lean status:** Partial formalization: Lean proves exact stacking numbers 4 for the triangle and 8 for the pentagon. The general formula for larger odd cycles is not formalized. [Lean source and replay](lean/). **Review status:** AI-assisted manuscript; not externally refereed.


**Result.** For the ordinary undirected pebbling move (two at a vertex become one at a neighbor), the stacking number is 4 on C3, 8 on C5, and **5·2^(n−1)−3 on every C_(2n+1) with n≥3**. Stacking means moving all surviving pebbles to one vertex, which may be chosen after seeing the initial configuration.

This is an AI-generated, computer-assisted research proof, not a peer-reviewed publication. Start with [the theorem and proof map](math_research/THEOREM.md). The proof exhibits a bad configuration one pebble below the claimed threshold for the entire family, proves the upper bound uniformly beyond a fixed cutoff, and proves all remaining finite cases with replayable exhaustive certificates. No finite sequence was extrapolated to all sizes.

## Replaying

The short route requires Python 3 with NumPy, the system Z3 shared library, and a C++17 compiler such as g++. Source only: no precompiled binary, pickled input or network access is required. On systems with a nonstandard library path, set Z3_LIBRARY to the Z3 shared library. The scripts were tested on 64-bit Linux.

From this folder:

    python replay.py all

Individual steps:

    python replay.py lower
    python replay.py adjacent
    python replay.py large
    python replay.py small
    python replay.py boxes
    python replay.py prices

The small step directly enumerates C3,C5,C7,C9,C11. The boxes step regenerates the entire finite inputs and proves n=6..9, including C15, C17 and C19. The prices step proves n=10,11 by exponential moments, then n=12..20 using signed interval budgets and finite prices. The large step checks the base arithmetic used to extend to n≥21. The universal lower certificate and the symbolic adjacent-purse checks are separate steps. No solver output of “unknown” and no incomplete search is accepted. Reference outputs are in the expected folder. Node counts may differ on machines with different branch ordering, but every input bin must be verified.

A large, optional independent check of C13 is:

    g++ -std=c++17 -O3 math_research/loserfast.cpp -o loserfast
    ./loserfast 13

It has a much larger memory/time footprint than the default box method. Compare the last lines with expected/fast13.txt: one bad symmetry class at 156 pebbles and none at 157.

Some proof components are kept in chronological order and describe the narrower theorem each originally established. The scope of the final result is given above and in THEOREM.md.

## Prior work

* Tamás Csernák and Lajos Soukup, [Stacking and Clearing in Graph Pebbling](https://arxiv.org/abs/2604.22341). Introduces the stacking-number problem; the odd-cycle question appears in the concluding section.
* John Fairfax-Ball, [The stacking number of a tree](https://arxiv.org/abs/2609.31811), version 2. The rooted branch-message criterion is used for some positive path certificates.
* Tamás Csernák and Lajos Soukup, [The Almost Stacked Hypothesis: A Conjectural Analogue of Sjöstrand’s Cover Pebbling Theorem](https://arxiv.org/abs/2610.09650). Related conjectural context.

The finite price methods and exact cycle recognizer used by this proof are described in [cycle_recognition.md](math_research/cycle_recognition.md). SHA256SUMS records the packaged source and reference outputs.

Independent reproductions of the constraint calculations:
- `python3 review/check_adjacent_exact.py math_research` checks the budget cases by exact integer elimination rather than Z3.
- `python3 review/check_price_exclusions_exact.py math_research` uses NumPy and SciPy to propose separating certificates and verifies them using exact integer arithmetic.
