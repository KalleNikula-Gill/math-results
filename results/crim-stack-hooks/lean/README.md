# CRIM Conjecture 8: stacking inside a losing hook

**Lean status:** Verified for all fitting hook/partition pairs in the CRIM boundary-word model, with normal-play loss defined by the actual game recursion in [`BoundaryGame.lean`](../../crim-even-rank/lean/BoundaryGame.lean). No computation cutoff, conditional peel criterion, or extra axiom.

The theorem is `CrimStack.stack_losing` in [`Stack.lean`](Stack.lean). A nonempty Ferrers boundary has shape `H ++ middle ++ V`. A hook with `br+1` rows and `bc+1` columns is `H V^br H^bc V`; the fit conditions bound the inner word's number of `V` steps by `br` and its number of `H` steps by `bc`. The empty inner partition leaves the hook unchanged. The separate theorem `CrimStack.stack_rows` checks that the stacking boundary yields the standard resulting rows: extra bottom rows of width one, inner row widths shifted by one, then the top hook row.

The proof uses the verified 17-state normal-play automaton. After starting at the original initial state and the three possible starting states for the inner part of a stack, there are 29 reachable four-state tuples to check through the inner word. Lean checks closure under both letters and the needed implications by kernel reduction. A two-step periodicity of the added runs reduces the suffix and prefix to finitely many cases, including zero length; induction covers runs of every length. Even normalized boundary length for losing positions supplies the necessary parity of those two run lengths.

Reproduce with Lean 4.24.0:

```sh
./verify.sh
```

Only Std is used, so there is no dependency on Mathlib despite sharing the batch's pinned Lean toolchain. Both Lean commands use `-DwarningAsError=true`. The files print the axioms of the headline results; only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` appear.

Manuscript: [Stacking a losing CRIM partition into a losing hook](https://github.com/KalleNikula-Gill/math-results/blob/main/results/crim-stack-hooks/PROOF.md).
