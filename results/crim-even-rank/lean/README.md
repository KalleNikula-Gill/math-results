# CRIM: normal-play outcomes and even Dyson rank

`BoundaryGame.lean` models positions by their horizontal/vertical boundary words. A move removes **any single letter** of the normalized word; normalization removes initial V's (zero-width rows) and terminal H's (columns outside the resulting diagram). Normalization is delayed until the next move, which makes deletion witnesses straightforward. `Losing` is defined by well-founded normal-play recursion, not by a conjectured invariant.

* `exact_outcome`: for every word, losing is equivalent to acceptance by the explicit 17-state deterministic automaton `eval q0`.
* `even_length_of_losing` and `even_dyson_rank`: every losing normalized boundary has even length, and its signed horizontal-minus-vertical count is even. This is Conjecture 1 in boundary-word coordinates, for all sizes. The positive partition's largest width and number of rows are the counts of H and V. There is no separate Lean equivalence with a data type of Ferrers diagrams.

**Proof method.** The 155-state certificate simultaneously summarizes acceptance of a suffix and acceptance after any one deletion, for each of the 17 possible starting states. Lean checks the base case and all finite transitions, then uses induction on the word. On normalized inputs the two acceptance tests are complementary, and accepting states have even length. Well-founded induction proves the machine decides normal play. The finite number of states is not a cutoff on word length. The optional Python program reconstructs the state tables; no theorem depends on the program.

**Peel formula.** The independent `Crim.lean` models the same rules in positive run-length blocks, proves exactly which moves preserve parity, proves every such move lowers the manuscript's peel count by one, and reduces the closed-form peel classification to the odd-word move lemma. The block-file classification theorem is conditional. Neither a Lean identification of the automaton with the closed-form peel statistic nor the odd-word lemma for the block encoding is claimed here.

Reproduce with Lean 4.24.0 (only Std is required):
```sh
lean -DwarningAsError=true Crim.lean
lean -DwarningAsError=true BoundaryGame.lean
```
Source manuscript: <https://github.com/KalleNikula-Gill/math-results/blob/main/results/crim-even-rank/PROOF.md>.
