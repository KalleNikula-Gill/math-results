# Lean formalization

`MurthyGap.murthy_gap_eleven` in `Complete.lean` proves a reachable gap of
11 in the exact greedy sequence using Mathlib's prime factorization and
its multiplicity multiset. The disproof does not replay the sequence up to
14,986,230: the general prime reachability lemma reduces the proof to exact
local arithmetic. No claim of unbounded gaps is made, and Lean does not
verify the gap-53 and gap-103 extensions.

```sh
lake update
lake exe cache get
lake env lean Complete.lean
```

`Witness.lean` is a separate Std-only arithmetic replay of the small
certificate. Both replays use Lean's `native_decide` and its standard
compiler trust boundary. No custom axioms or unfinished proof terms occur.
