# Lean verification

`BertokHajdu.counterexample` proves both halves of the counterexample: no nonnegative integer exponents solve the equation, and for every natural modulus at least two there are such exponents solving the congruence. The equation is written with its negative term moved to the right; equality and congruence are both expressed over natural numbers with nonnegative terms.

From this directory run `lake exe cache get`, then `lake env lean -DwarningAsError=true BertokHajdu.lean`. The project pins Lean 4.24.0 and Mathlib f897ebcf. The file prints the dependency list `[propext, Classical.choice, Quot.sound]`. No native evaluation axiom or extra assumption is used.
