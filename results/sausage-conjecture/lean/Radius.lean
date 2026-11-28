import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Dimension-free Euclidean circumradius lower bound, one geometric lemma from
the facet calculation, stated in squared coordinates over any ordered field. -/
namespace Sausage
open scoped BigOperators
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F] {n m : ℕ}

omit [LinearOrder F] [IsStrictOrderedRing F] in
/-- Algebraic centroid identity in one coordinate, summing ordered pairs. -/
theorem coordinate_identity (x : Fin n → F) :
    (∑ i, ∑ j, (x i - x j)^2) =
    2 * (n : F) * (∑ i, (x i)^2) - 2 * (∑ i, x i)^2 := by
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring

def sqDist (x y : Fin m → F) := ∑ l, (x l-y l)^2

/-- If n positive equidistant points are separated by at least 2, their
common squared radius ρ from the coordinate origin is at least 2(n−1)/n.
For a codimension-j face, substitute n=j+1 and translate the foot to 0. -/
theorem circumradius (hn : 0 < n) (v : Fin n → Fin m → F) (ρ : F)
    (hsphere : ∀ i, (∑ l, (v i l)^2) = ρ)
    (hsep : ∀ i j, i ≠ j → 4 ≤ sqDist (v i) (v j)) :
    2*((n : F)-1)/(n : F) ≤ ρ := by
  have hrow (i : Fin n) : ((n : F)-1)*4 ≤ ∑ j, sqDist (v i) (v j) := by
    have h := Finset.sum_le_sum (s := Finset.univ) (f := fun j => if j = i then (0:F) else 4)
        (g := fun j => sqDist (v i) (v j)) (fun j _ => by
          dsimp only
          split
          next hh => simp [hh, sqDist]
          next hh => exact hsep i j (Ne.symm hh))
    have haux : (∑ j : Fin n, (if j = i then (0:F) else 4)) =
        (∑ j : Fin n, ((4:F) - if j = i then 4 else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp_all
    rw [haux, Finset.sum_sub_distrib] at h
    simpa [sub_mul] using h
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
  have hdist : (∑ i, ∑ j, sqDist (v i) (v j)) =
      ∑ l, (2*(n : F)*(∑ i, (v i l)^2) - 2*(∑ i, v i l)^2) := by
    simp_rw [sqDist]
    calc
      _ = ∑ i, ∑ l, ∑ j, (v i l - v j l)^2 := by
        apply Finset.sum_congr rfl
        intro i _; rw [Finset.sum_comm]
      _ = ∑ l, ∑ i, ∑ j, (v i l - v j l)^2 := Finset.sum_comm
      _ = _ := by simp_rw [coordinate_identity]
  rw [hdist, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm] at hall
  simp only [hsphere, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hall
  have hpos : (0:F) < n := by exact_mod_cast hn
  have hnon : 0 ≤ ∑ l, 2*(∑ i, v i l)^2 := Finset.sum_nonneg (fun _ _ => by positivity)
  apply (div_le_iff₀ hpos).2
  apply le_of_mul_le_mul_left (a := 2*(n:F)) _ (by positivity)
  linarith
#print axioms coordinate_identity
#print axioms circumradius
end Sausage
