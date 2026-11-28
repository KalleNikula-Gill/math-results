import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-! A 39-vertex counterexample to completeness of Burghart's M.
The interpretation of the recursively defined A and M as the counting
polynomials is by Burghart, Lemmas 6–8 (not reproved here).
All trees used have at most two children. -/
namespace Burghart

inductive Tree where
  | leaf
  | one (a : Tree)
  | two (a b : Tree)
  deriving Repr

open Tree

/-- Rooted unordered isomorphism on trees of outdegree at most two.
A root-preserving isomorphism bijects the immediate subtrees. For two
children its bijection is either the identity or the transposition. -/
def Iso : Tree → Tree → Prop
  | .leaf, .leaf => True
  | .one a, .one b => Iso a b
  | .two a b, .two c d =>
      (Iso a c ∧ Iso b d) ∨ (Iso a d ∧ Iso b c)
  | _, _ => False

def size : Tree → Nat
  | .leaf => 1
  | .one a => 1 + size a
  | .two a b => 1 + size a + size b

def U := one leaf
def V := two leaf leaf
def Xt := two leaf (one V)
def Yt := one (two leaf U)
def P := two Xt U
def Q := two Yt V
def S0 := two P P
def S1 := two P Q
def S2 := two Q Q
def T := two S0 S2
def Tp := two S1 S1

theorem orders : size T = 39 ∧ size Tp = 39 := by decide

theorem distinctShapes : ¬ Iso T Tp := by
  simp [T, Tp, S0, S1, S2, P, Q, Xt, Yt, U, V, Iso]

section Algebra
variable {R : Type*} [CommRing R]

def A (x y : R) : Tree → R
  | .leaf => y
  | .one a => y + x * A x y a
  | .two a b => y + x * (A x y a * A x y b)

/-- k is division of the separation polynomial by z. Specializing k
to divX below is exact formal polynomial division by the indeterminate. -/
def M (x y z : R) (k : R → R) : Tree → R
  | .leaf => 1
  | .one a => k (1 - A z (1-z) (.one a)) + x * M x y z k a
  | .two a b => k (1 - A z (1-z) (.two a b)) +
      x * (M x y z k a * A x y b + M x y z k b * A x y a)

theorem seed (x y : R) : A x y P = A x y Q := by
  simp only [P, Q, Xt, Yt, U, V, A]
  ring

/-- Every A-collision gives this M-collision; there is no hypothesis on
the two seed M values or on k. -/
theorem liftCollision (x y z : R) (k : R → R) (p q : Tree)
    (h : ∀ u v : R, A u v p = A u v q) :
    M x y z k (two (two p p) (two q q)) =
    M x y z k (two (two p q) (two p q)) := by
  simp only [M, A, h]
  ring

end Algebra

/-- ℤ[x][y][z]: the outermost polynomial variable is z. -/
abbrev XYZ := Polynomial (Polynomial (Polynomial ℤ))

/-- The numerator has no constant term in z, hence divX is exact. -/
theorem separation_exact (t : Tree) :
    let p : XYZ := 1 - A Polynomial.X (1 - Polynomial.X) t
    Polynomial.X * p.divX = p := by
  dsimp only
  let p : XYZ := 1 - A Polynomial.X (1 - Polynomial.X) t
  have h : p.coeff 0 = 0 := by
    cases t <;> simp [p, A]
  simpa only [h, map_zero, add_zero] using Polynomial.X_mul_divX_add p

noncomputable def actualM : Tree → XYZ :=
  M (Polynomial.C (Polynomial.C Polynomial.X)) (Polynomial.C Polynomial.X)
    Polynomial.X (fun p : XYZ => p.divX)

theorem counterexample :
    size T = 39 ∧ size Tp = 39 ∧ ¬ Iso T Tp ∧ actualM T = actualM Tp := by
  refine ⟨orders.1, orders.2, distinctShapes, ?_⟩
  exact liftCollision _ _ _ _ P Q seed

#print axioms counterexample
end Burghart
