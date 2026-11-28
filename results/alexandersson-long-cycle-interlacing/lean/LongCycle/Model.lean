import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace LongCycle
open Polynomial Equiv
open scoped BigOperators

/-- The cycle through each label has no positive return time below k. -/
def Allowed {α : Type*} (k : ℕ) (σ : Perm α) : Prop :=
  ∀ i : α, ∀ d : Fin k, 0 < d.val → (σ ^ d.val) i ≠ i

instance {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (σ : Perm α) : Decidable (Allowed k σ) :=
  inferInstanceAs (Decidable (∀ i : α, ∀ d : Fin k, 0 < d.val → (σ ^ d.val) i ≠ i))

/-- Number of strict excedances, in the standard order on labels. -/
def exc {α : Type*} [Fintype α] [LinearOrder α] (σ : Perm α) : ℕ :=
  ∑ i, if i < σ i then 1 else 0

/-- Ordinary excedance generating polynomial, including the empty permutation. -/
noncomputable def E (n k : ℕ) : ℤ[X] :=
  ∑ σ : Perm (Fin n), if Allowed k σ then X ^ exc σ else 0

theorem allowed_inv_iff {n k : ℕ} (σ : Perm (Fin n)) : Allowed k σ⁻¹ ↔ Allowed k σ := by
  unfold Allowed
  constructor
  · intro h i d hd he
    apply h i d hd
    rw [inv_pow, Equiv.Perm.inv_eq_iff_eq]
    exact he.symm
  · intro h i d hd he
    rw [inv_pow, Equiv.Perm.inv_eq_iff_eq] at he
    exact h i d hd he.symm

theorem no_fixed {n k : ℕ} {σ : Perm (Fin n)} (hk : 2 ≤ k) (h : Allowed k σ) (i : Fin n) :
    σ i ≠ i := by
  simpa using h i ⟨1, by omega⟩ Nat.zero_lt_one

theorem exc_inv_add {n : ℕ} (σ : Perm (Fin n)) (h : ∀ i, σ i ≠ i) :
    exc σ + exc σ⁻¹ = n := by
  have h' : exc σ⁻¹ = ∑ i, if σ i < i then 1 else 0 := by
    unfold exc
    rw [← Equiv.sum_comp σ (fun i => if i < σ⁻¹ i then (1:ℕ) else 0)]
    simp
  rw [h', exc, ← Finset.sum_add_distrib]
  calc
    _ = ∑ _i : Fin n, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases lt_or_gt_of_ne (h i) with hi | hi <;> simp [hi, hi.asymm]
    _ = _ := by simp

/-- Insert a new smallest label into the edge a → σ a. The equivalence
decomposeFin supplies the inverse operation for every possible new permutation. -/
def insertAfter {n : ℕ} (σ : Perm (Fin n)) (a : Fin n) : Perm (Fin (n+1)) :=
  Equiv.Perm.decomposeFin.symm ((σ a).succ, σ)

theorem exc_insertAfter {n : ℕ} (σ : Perm (Fin n)) (a : Fin n) :
    exc (insertAfter σ a) = if a < σ a then exc σ else exc σ + 1 := by
  classical
  have he (i : Fin n) (hi : i ≠ a) : insertAfter σ a i.succ = (σ i).succ := by
    simp [insertAfter, Equiv.swap_apply_def, σ.injective.ne hi]
  have ha : insertAfter σ a a.succ = 0 := by simp [insertAfter]
  have hz : 0 < insertAfter σ a 0 := by simp [insertAfter]
  unfold exc
  rw [Fin.sum_univ_succ, if_pos hz]
  let e : Fin n → ℕ := fun i => if i < σ i then 1 else 0
  let g : Fin n → ℕ := fun i => if i.succ < insertAfter σ a i.succ then 1 else 0
  have hg : ∑ i ∈ Finset.univ.erase a, g i = ∑ i ∈ Finset.univ.erase a, e i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [g, e, he i (Finset.mem_erase.mp hi).1]
  change 1 + ∑ i, g i = if a < σ a then ∑ i, e i else (∑ i, e i) + 1
  rw [← Finset.sum_erase_add _ g (Finset.mem_univ a), ← Finset.sum_erase_add _ e (Finset.mem_univ a), hg]
  by_cases h : a < σ a <;> simp [g,e,ha,h,Nat.add_comm]

end LongCycle
