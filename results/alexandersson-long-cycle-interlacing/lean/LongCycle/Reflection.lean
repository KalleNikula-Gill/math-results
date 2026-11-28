import LongCycle.Shape
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace LongCycle
open Equiv Polynomial
open scoped BigOperators

theorem realE_eval (n k : ℕ) (x : ℝ) :
    (realE n k).eval x = ∑ σ : Perm (Fin n), if Allowed k σ then x^exc σ else 0 := by
  classical
  simp only [realE,E,Polynomial.map_sum,Polynomial.eval_finset_sum]
  apply Finset.sum_congr rfl
  intro σ _
  split_ifs <;> simp

theorem reciprocal_eval (n k : ℕ) (hk : 2 ≤ k) (t : ℝ) (ht : t ≠ 0) :
    t^n * (realE n k).eval t⁻¹ = (realE n k).eval t := by
  classical
  simp only [realE_eval]
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.inv (Perm (Fin n))) (fun σ => if Allowed k σ then t^exc σ else 0)]
  apply Finset.sum_congr rfl
  intro σ _
  change t^n * (if Allowed k σ then t⁻¹^exc σ else 0) = if Allowed k σ⁻¹ then t^exc σ⁻¹ else 0
  simp only [allowed_inv_iff]
  by_cases h : Allowed k σ
  · have he := congrArg (fun m : ℕ => t^m) (exc_inv_add σ (no_fixed hk h))
    change t^(exc σ + exc σ⁻¹) = t^n at he
    rw [if_pos h,if_pos h,←he,pow_add,inv_pow]
    field_simp
  · simp [h]

def scaledValue (n k : ℕ) (s : ℝ) : ℝ :=
  let t := -Real.exp (-s)
  (realE n k).eval t / (1-t)^n

theorem scaled_reflection (n k : ℕ) (hk : 2 ≤ k) (s : ℝ) :
    scaledValue n k (-s) = (-1:ℝ)^n * scaledValue n k s := by
  let t := -Real.exp (-s)
  have hn : t < 0 := neg_neg_of_pos (Real.exp_pos _)
  have ht : t ≠ 0 := hn.ne
  have hd : 1-t ≠ 0 := by linarith
  have hneg : -Real.exp (- -s) = t⁻¹ := by simp [t, Real.exp_neg]
  have h : 1-t⁻¹ = -(1-t)/t := by field_simp; ring
  simp only [scaledValue,hneg]
  change (realE n k).eval t⁻¹ / (1-t⁻¹)^n = _ * ((realE n k).eval t/(1-t)^n)
  rw [h,div_pow,neg_pow,div_div_eq_mul_div, mul_comm ((realE n k).eval _),reciprocal_eval n k hk t ht]
  have hh : ((-1:ℝ)^n)*((-1:ℝ)^n) = 1 := by rw [←mul_pow]; norm_num
  field_simp [hd]
  linear_combination (-(realE n k).eval t) * hh

end LongCycle
