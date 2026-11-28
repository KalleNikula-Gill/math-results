import LongCycle.Recurrence

noncomputable section
namespace LongCycle
open Equiv Equiv.Perm Polynomial
open scoped BigOperators

theorem empty_row (k : ℕ) : E 0 k = 1 := by
  classical
  have h (σ : Perm (Fin 0)) : Allowed k σ := fun i => Fin.elim0 i
  simp [E,h,exc]

theorem no_short_row {k n : ℕ} (hn : 0 < n) (hs : n < k) : E n k = 0 := by
  classical
  have h (σ : Perm (Fin n)) : ¬Allowed k σ := by
    intro ha
    let i : Fin n := ⟨0,hn⟩
    have lo := (allowed_iff_orbit σ).mp ha i
    have up := (orbit σ i).card_le_univ
    simp only [Fintype.card_fin] at up
    omega
  simp [E,h]

theorem one_cycle_sector {k n : ℕ} (hkn : k ≤ n) (hn : n < 2*k) (σ : Perm (Fin n)) :
    Allowed k σ ↔ Allowed n σ := by
  rw [allowed_iff_orbit,allowed_iff_orbit]
  refine ⟨fun h i => ?_,fun h i => hkn.trans (h i)⟩
  have hall : orbit σ i = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro j
    by_contra hj
    have hdis : Disjoint (orbit σ i) (orbit σ j) := by
      apply Finset.disjoint_left.mpr
      intro x hi hx
      exact hj (mem_orbit.mpr ((mem_orbit.mp hi).trans (mem_orbit.mp hx).symm))
    have hu := (orbit σ i ∪ orbit σ j).card_le_univ
    rw [Finset.card_union_of_disjoint hdis,Fintype.card_fin] at hu
    have := h i
    have := h j
    omega
  simp [hall]

theorem single_eq_E {k n : ℕ} (hkn : k ≤ n) (hn : n < 2*k) : E n k = E n n := by
  unfold E
  simp only [one_cycle_sector hkn hn]

theorem single_rec (n : ℕ) (hn : 2 ≤ n) :
    E (n+1) (n+1) = C (n:ℤ)*X*E n n + X*(1-X)*(E n n).derivative := by
  rw [← single_eq_E (k:=n) (n:=n+1) (by omega) (by omega),insertion_recurrence n n hn]
  simp [no_short_row (k:=n) (n:=1) (by omega) (by omega)]

end LongCycle
