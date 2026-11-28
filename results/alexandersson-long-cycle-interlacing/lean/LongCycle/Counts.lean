import LongCycle.Model
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.NormNum

namespace LongCycle
open Polynomial Equiv
open scoped BigOperators

/-- Each actual permutation occurs once in the finite set used for computation. -/
def allPerms (n : ℕ) : Finset (Perm (Fin n)) :=
  ⟨permsOfList (List.finRange n), nodup_permsOfList (List.nodup_finRange n)⟩

theorem allPerms_eq_univ (n : ℕ) : allPerms n = Finset.univ := by
  ext σ
  have h : σ ∈ permsOfList (List.finRange n) :=
    mem_permsOfList_of_mem (fun i _ => List.mem_finRange i)
  simpa [allPerms] using h

def countAt (n k d : ℕ) : ℕ :=
  ((allPerms n).filter fun σ => Allowed k σ ∧ exc σ = d).card

theorem coeff_E (n k d : ℕ) : (E n k).coeff d = (countAt n k d : ℤ) := by
  classical
  rw [E, finset_sum_coeff, countAt, allPerms_eq_univ, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : Allowed k σ <;> simp [h, coeff_X_pow, eq_comm]

def counts (n k : ℕ) : List ℕ := (List.range (n+1)).map (countAt n k)

theorem exc_le {n : ℕ} (σ : Perm (Fin n)) : exc σ ≤ n := by
  calc
    exc σ ≤ ∑ _i : Fin n, (1:ℕ) := Finset.sum_le_sum fun _ _ => by split <;> omega
    _ = n := by simp

theorem countAt_of_gt {n k d : ℕ} (hd : n < d) : countAt n k d = 0 := by
  simp only [countAt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro σ _ h
  have hh := exc_le σ
  omega

theorem counts_get (n k d : ℕ) : ((counts n k)[d]?).getD 0 = countAt n k d := by
  by_cases h : d < n+1
  · simp [counts,h]
  · have h' := countAt_of_gt (k:=k) (by omega : n < d)
    simp [counts,h,h']

end LongCycle
