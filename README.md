# Math results

AI-assisted mathematical work collected by Kalle Nikula-Gill. Each result has its own directory with a proof, a statement of its scope, and any supporting computations or Lean files.

| Result | Claim | Manuscript | Formalization |
| --- | --- | --- | --- |
| Defant’s weighted-tree Narayana question | A 107-vertex weighted star gives a Narayana sum with a nonreal zero. | [Paper](results/defant-weighted-star/paper/paper.pdf) | [Lean project](results/defant-weighted-star/lean/) |
| q-Fibonomial unimodality | The factorial quotient has weakly unimodal coefficients for every pair of positive indices. | [Paper](results/q-fibonomial-unimodality/paper/paper.pdf) | [Lean project](results/q-fibonomial-unimodality/lean/) |
| Rectilinear crossing number of K₂₈ | The exact minimum is 7,234 crossing pairs. | [Paper](results/k28-rectilinear-crossing/paper/paper.pdf) | [Lean project](results/k28-rectilinear-crossing/lean/) |

## Reproduce a result

Start with the README in the result directory. The paper gives the mathematical argument, the supplement contains exact computations used by that argument, and the Lean project records its pinned toolchain and proof dependencies. Machine verification and journal peer review are separate; these manuscripts have not been peer reviewed.

## Additional proofs and counterexamples

These AI-assisted working proofs were reviewed mathematically. Lean status is listed per result. Some include computer-assisted finite checks. They have not been externally refereed, and no priority claim is made.

| Result | Claim | Lean status |
| --- | --- | --- |
| [Scheinerman–Ullman fractional Hamiltonicity](results/fractional-hamiltonicity/) | Every 2-tough finite simple graph on at least three vertices has a fractional Hamiltonian solution. | [Safe deletion and re-embedding Lean checked](results/fractional-hamiltonicity/lean/) |
| [Odd-cycle stacking](results/odd-cycle-stacking/) | The stacking number of C₍₂ₙ₊₁₎ is 5·2ⁿ⁻¹−3 for n ≥ 3, with 4 and 8 for C₃ and C₅. | [Triangle and pentagon Lean checked](results/odd-cycle-stacking/lean/) |
| [Even-cycle stacking](results/even-cycle-stacking/) | The stacking number of C₂ₙ is 2ⁿ⁺¹−1 for n ≥ 2. | [Uniform lower bound Lean checked](results/even-cycle-stacking/lean/) |
| [Odd-cycle clearing](results/odd-cycle-clearing/) | The clearing number of C₍₂ₙ₊₁₎ is 3·2ⁿ−2 for n ≥ 1. | [Uniform lower bound Lean checked](results/odd-cycle-clearing/lean/) |
| [Fejes Tóth’s sausage conjecture](results/sausage-conjecture/) | In dimensions at least five, a line of touching balls minimizes the convex hull volume among finite packings of equal balls. | [Scalar certificates and circumradius lemma Lean checked](results/sausage-conjecture/lean/) |
| [Weak tiling by intervals](results/weak-tiling-intervals/) | An explicit finite union of intervals weakly tiles the line but does not tile by translations. | [Interval identity and finite non-tiling Lean checked](results/weak-tiling-intervals/lean/) |
| [Positive-definite weak tiling](results/positive-definite-weak-tiling/) | A 90-point mask in ℤ/2700 answers two questions negatively using one construction. | [Finite cyclic counterexample Lean checked](results/positive-definite-weak-tiling/lean/) |
| [Devriendt resistance positivity](results/resistance-positivity/) | A 74-vertex graph of toughness 38/25 has a negative-curvature vertex under every positive conductance assignment. | [Spanning-tree obstruction and exhibited cut Lean checked](results/resistance-positivity/lean/) |
| [Burghart’s rooted-tree invariant](results/burghart-tree-invariant/) | Two nonisomorphic rooted trees on 39 vertices have the same invariant M. | [Lean checked from the published recurrences](results/burghart-tree-invariant/lean/) |
| [Subprime recurrence 2-cycles](results/subprime-two-cycles/) | Divisibility holds when c₁ ≠ 0; it can fail in the literal extension c₁ = 0. | [Main theorem and counterexamples Lean checked](results/subprime-two-cycles/lean/) |
| [Pittel’s second-moment conjecture](results/pittel-second-moment/) | The normalized second moment diverges for every positive sublinear imbalance. | [Moment identities and conditional divergence Lean checked](results/pittel-second-moment/lean/) |
| [Bondy’s minimum-degree longest-cycle conjecture](results/bondy-longest-cycle/) | An independent proof of the minimum-degree specialization; not the stronger degree-sum conjecture. | [Path-chord packing and degree contradiction Lean checked](results/bondy-longest-cycle/lean/) |
| [Green’s Problem 39](results/green-39-random-translates/) | With high probability, no fixed multiple of √p translates covers ℤ/pℤ for a random subset of size ⌊√p⌋. | [Witness packing and alignment lemmas Lean checked](results/green-39-random-translates/lean/) |
| [CRIM Conjecture 1](results/crim-even-rank/) | A boundary-word rule classifies normal-play losing positions and implies even Dyson rank. | [Even Dyson rank Lean checked in boundary words](results/crim-even-rank/lean/) |
| [CRIM Conjecture 6](results/crim-conway-pair/) | Among nonempty partitions, pair (0,1) occurs exactly for even-by-even hooks; the empty partition also has this pair. | [All hooks and misère-zero classifier Lean checked](results/crim-conway-pair/lean/) |
| [CRIM Conjecture 7](results/crim-meld-thick-hooks/) | Melding losing thick hooks preserves losing play. | [Meld theorem Lean checked in boundary words](results/crim-meld-thick-hooks/lean/) |
| [CRIM Conjecture 8](results/crim-stack-hooks/) | Stacking a losing position into a losing hook preserves losing play when defined. | [Stacking theorem Lean checked in boundary words](results/crim-stack-hooks/lean/) |
| [CRIM Conjecture 9](results/crim-parity-self-conjugate/) | Classifies the winning parity self-conjugate positions. | [Odd-stack winning direction Lean checked](results/crim-parity-self-conjugate/lean/) |

## Partial results on broader problems

| Problem | Established scope | Lean status |
| --- | --- | --- |
| [Alexandersson’s long-cycle excedance interlacing](results/alexandersson-long-cycle-interlacing/) | Strict interlacing in explicit parameter regions, including all cutoffs once n ≥ 64·10³². The remaining finite range is unresolved here. | Restricted theorems Lean-checked; full problem not verified |
| [Alikhani–Peng domination polynomial conjecture](results/alikhani-peng-few-leaf-trees/) | All trees with at most six leaves, a restricted seven-leaf family, and all trees of sufficiently large order with no explicit universal cutoff. The all-tree statement is unresolved here. | [Rooted polynomial recurrence and stars Lean checked](results/alikhani-peng-few-leaf-trees/lean/) |
| [Bermond–Thomassen, four directed cycles](results/bermond-thomassen-four-cycles/) | A smallest counterexample at minimum outdegree seven, if one exists, has order 18–87. | [Feedback bounds and incidence calculations Lean checked](results/bermond-thomassen-four-cycles/lean/) |
| [Hadamard maximal determinant, order 23](results/hadamard-maximal-determinant-23/) | The normalized maximum lies between 662,671,875 and 689,999,999. | [Explicit lower-bound witness Lean checked](results/hadamard-maximal-determinant-23/lean/) |
| [Lih–Wang permanent inequality](results/lih-wang-order-four/) | Order four for the full stated mixing interval, plus a restricted larger-order family. | [Full order-four inequality Lean checked](results/lih-wang-order-four/lean/) |

## November 2026 collection

[Browse the additional manuscripts and Lean checks](results/november-2026-collection.md). The collection includes 72 results in 71 manuscripts. Each result page records exactly what was checked and what remains outside Lean.
