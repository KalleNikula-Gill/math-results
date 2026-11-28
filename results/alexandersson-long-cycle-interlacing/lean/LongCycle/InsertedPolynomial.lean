import LongCycle.Insertion
import Mathlib.Algebra.Polynomial.Derivative

namespace LongCycle
open Equiv Polynomial
open scoped BigOperators

/-- This portion consists of all ordinary insertions in an admissible row. -/
noncomputable def ordinary (n k : ℕ) : ℤ[X] :=
  ∑ τ : Perm (Fin (n+1)), if Allowed k τ ∧ k < (orbit τ 0).card then X^(exc τ) else 0

noncomputable def boundary (n k : ℕ) : ℤ[X] :=
  ∑ τ : Perm (Fin (n+1)), if Allowed k τ ∧ (orbit τ 0).card = k then X^(exc τ) else 0

theorem split_row (n k : ℕ) : E (n+1) k = ordinary n k + boundary n k := by
  classical
  rw [E,ordinary,boundary,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro τ _
  by_cases h : Allowed k τ
  · have ht := (allowed_iff_orbit τ).mp h 0
    rcases ht.eq_or_lt with hs | hs
    · simp [hs]
    · simp [h,hs,hs.ne']
  · simp [h]

theorem ordinary_eq_sum (n k : ℕ) (hk : 2 ≤ k) :
    ordinary n k = ∑ σ : Perm (Fin n), if Allowed k σ then ∑ a : Fin n, X^(exc (insertAfter σ a)) else 0 := by
  classical
  unfold ordinary
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm]
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fin.sum_univ_succ]
  have h0 : ¬ Allowed k (Equiv.Perm.decomposeFin.symm (0,σ)) := by
    intro h
    exact no_fixed hk h 0 (by simp)
  simp only [h0, false_and, if_false, zero_add]
  rw [← Equiv.sum_comp σ]
  change (∑ a : Fin n, if Allowed k (insertAfter σ a) ∧ k < (orbit (insertAfter σ a) 0).card then
    X ^ exc (insertAfter σ a) else 0) = _
  simp_rw [ordinary_insertion_iff]
  split_ifs with h <;> simp

theorem sum_insert_weight {n : ℕ} (σ : Perm (Fin n)) :
    (∑ a : Fin n, (X:ℤ[X]) ^ exc (insertAfter σ a)) =
      C (n:ℤ)*X*(X^(exc σ)) + X*(1-X)*derivative (X^(exc σ)) := by
  classical
  let e := exc σ
  let s := Finset.univ.filter (fun a => a < σ a)
  have hs : s.card = e := by simp [s,e,exc]
  have hr : (Finset.univ.filter (fun a => ¬ a < σ a)).card = n-e := by
    have hh := Finset.filter_card_add_filter_neg_card_eq_card (s:=Finset.univ) (p:=fun a => a < σ a)
    change s.card + _ = _ at hh
    rw [hs,Finset.card_univ,Fintype.card_fin] at hh
    omega
  have he : e ≤ n := exc_le σ
  simp_rw [exc_insertAfter, apply_ite (fun j => (X:ℤ[X])^j)]
  rw [Finset.sum_ite, Finset.sum_const,Finset.sum_const]
  change s.card • (X:ℤ[X])^e + _ • X^(e+1) = _
  rw [hs,hr]
  have hs' : X * (X^(e-1) * C (e:ℤ)) = X^e*C (e:ℤ) := by
    cases e with
    | zero => simp
    | succ d => simp [pow_succ',mul_assoc]
  rw [derivative_X_pow]
  change _ = C (n:ℤ) * X * X^e + X*(1-X)*(C (e:ℤ)*X^(e-1))
  simp only [nsmul_eq_mul,← Polynomial.C_eq_natCast,pow_succ]
  push_cast [Nat.cast_sub he]
  rw [map_sub]
  calc
    _ = C (n:ℤ)*X*X^e + (1-X)*(X^e*C (e:ℤ)) := by ring
    _ = _ := by rw [← hs']; ring

theorem ordinary_eq_derivative (n k : ℕ) (hk : 2 ≤ k) :
    ordinary n k = C (n:ℤ)*X*E n k + X*(1-X)*(E n k).derivative := by
  classical
  rw [ordinary_eq_sum n k hk,E,derivative_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases ha : Allowed k σ
  · simpa [ha] using sum_insert_weight σ
  · simp [ha]

end LongCycle
