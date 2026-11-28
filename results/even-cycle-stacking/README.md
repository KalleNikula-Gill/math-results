# Stacking every even cycle

**Lean status:** Partial formalization: Lean proves the all-size lower bound and exact subthreshold obstructions. The matching upper bound is not formalized. [Lean source and replay](lean/). **Review status:** AI-assisted manuscript; not externally refereed.


**Theorem.** For n≥2, the stacking number of C₂ₙ is 2ⁿ⁺¹−1.

See **even_cycles.md** for the proof. Its main new ingredients are an exclusion for arbitrary distributions with a pile of at least 3·2ⁿ⁻¹−2, and a two-adjacent-pile theorem with a bonus of two thirds of the smaller pile. An interval-transfer argument proves the general result for n≥14; exact finite certificates cover the remaining cases. This is a computer-assisted proof, not a peer-reviewed publication or proof-assistant formalization. No assumption that a worst configuration has only one large pile is used.

**Replay.** Run `python3 replay.py` from this extracted directory. It uses only the Python 3 standard library and a C++17 compiler with GCC/Clang 128-bit integer and undefined-behavior sanitizer support. The exhaustive low-order retrograde (especially C12) can take substantially longer and use more memory than the later interval certificates. Use `python3 replay.py --skip-retrograde` to replay just the finite box proof and universal cutoff. Generated binaries, data and logs remain in the directory. No network access or package installation is needed. SHA256SUMS authenticates archive file identity against the supplied manifest, not the proof's correctness.

**Notes on references.** The supporting math notes in the support/ directory were developed for the odd-cycle problem. Only their explicitly identified cycle-independent lemmas are used here; their historical odd-cycle status reports are not hypotheses. The rooted-tree integral score is from John Fairfax-Ball, *The stacking number of a tree* (arXiv:2609.31811). The even-cycle lower bound and almost-stacked special case were known; elementary proofs of the forms needed are included here. The problem was posed by Tamás Csernák and Lajos Soukup (arXiv:2604.22341).
