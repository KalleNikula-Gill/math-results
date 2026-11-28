# CRIM Conjecture 7: melds of losing thick hooks

Lean 4.24.0 verifies the result for arbitrary finite melds, including the
empty meld. This package uses only the standard library.

* The normal-play recursion and its exact boundary-word outcome are
  independently checked in BoundaryGame.lean. A move deletes a letter
  from the stripped boundary word and strips the result before the next move.
* MeldThickHooks.lean proves that a word beginning HH and ending VV loses
  exactly when its length is even. After HH, the interior letters alternate
  the two parity classes of the four relevant states. The final VV accepts
  precisely the even class.
* A thick hook has run lengths b, r−a, c−b, a for its successive horizontal,
  vertical, horizontal and vertical steps, with b≥2, r−a≥1, c−b≥1 and a≥2.
  ThickHook stores the excesses above those minima. In particular its
  boundary starts HH and ends VV. Concatenation preserves both endpoints,
  and the sum of the lengths of losing inputs is even.
* encodeRows_meld proves that the row-width definition of the meld really
  gives boundary concatenation. CrimMeld.conjecture7 states the result
  for literal row sequences with the original parameter inequalities.
  Widths are stored bottom-first. No separate Ferrers-diagram cell-set model
  is used; the actual play is modeled on boundary words.

Run ./replay.sh with Lean 4.24.0 on PATH (or set LEAN to its executable).
The checker treats warnings as errors and prints the theorem's axiom
dependencies. Only standard Lean foundations occur; no assumed peel
criterion, sorryAx, or native computation oracle is used.

Source: [Bašić–Gottlieb–Krnc, Conjecture 7](https://arxiv.org/html/2606.16828v1#S5.SS1).
