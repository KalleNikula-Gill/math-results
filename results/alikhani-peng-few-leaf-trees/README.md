# Alikhani–Peng conjecture: trees with few leaves

**Lean status:** Partial formalization: Lean proves the rooted domination-polynomial recurrence and unimodality for all stars. The six-leaf, restricted seven-leaf, and eventual results are not formalized. [Lean source and replay](lean/). These are partial results, not a proof for all trees.

1. [At most six leaves](six-leaf-proof.txt): the domination polynomial is unimodal, with no bound on subdivisions. The proof reduces each skeleton to a finite range; run the exact Python verifier with --leaves 3, 4, 5 and 6. Use --shape for separate checks. Larger shapes take substantial compute.
2. [Restricted seven-leaf trees](seven-leaf-proof.md): the domination polynomial is unimodal if all skeleton paths have length at most three except for one pendant path of arbitrary length. Run node seven_leaf.js. It uses Burcroff–O’Brien’s path-extension lemma and exact finite mode checks. It does not cover arbitrary lengths on multiple paths.
3. [Sufficiently large trees](eventual-proof.md): some universal order cutoff exists, but this proof does not give its value or verify the remaining range.

AI-assisted working proofs; not externally refereed. [Problem source](https://arxiv.org/abs/0905.2251).
