import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option warningAsError true
namespace PittelMoments
open Finset

section Model
variable {Ω I : Type*} [Fintype Ω] [Fintype I]
/-- For a probability distribution, take nonnegative weights summing to 1. -/
def mean (w f : Ω → ℝ) := ∑ x, w x * f x

/-- Count stable candidates. `stable` says which preference profiles stabilize each candidate. -/
noncomputable def stableCount (stable : I → Ω → Bool) (x : Ω) : ℝ :=
  ∑ i, if stable i x then (1 : ℝ) else 0

noncomputable def indicator (stable : I → Ω → Bool) (i : I) (x : Ω) : ℝ :=
  if stable i x then 1 else 0

theorem splitMoment (w f : Ω → ℝ) (s : I → Ω → Bool) :
    mean w (fun x => stableCount s x * f x) =
      ∑ i, mean w (fun x => indicator s i x * f x) := by
  simp only [mean, stableCount, indicator, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

/-- Exact size-bias identity. The two symmetry hypotheses express common
stability probability and common joint first moment across candidate matchings. -/
theorem moment_ratio (w : Ω → ℝ) (s : I → Ω → Bool) (a : I)
    (hprob : ∀ i, mean w (indicator s i) = mean w (indicator s a))
    (hjoint : ∀ i, mean w (fun x => indicator s i x * stableCount s x) =
                    mean w (fun x => indicator s a x * stableCount s x)) :
    mean w (fun x => stableCount s x ^ 2) / mean w (stableCount s) ^ 2 =
      (mean w (fun x => indicator s a x * stableCount s x) / mean w (indicator s a)) /
        mean w (stableCount s) := by
  have h₁ := splitMoment w (fun _ => 1) s
  simp only [mul_one] at h₁
  rw [Finset.sum_congr rfl (fun i _ => hprob i)] at h₁
  have h₂ := splitMoment w (stableCount s) s
  rw [Finset.sum_congr rfl (fun i _ => hjoint i)] at h₂
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁ h₂
  simp only [pow_two, h₂, h₁, div_eq_mul_inv, mul_inv_rev]
  have hn : (Fintype.card I : ℝ) ≠ 0 := by
    haveI : Nonempty I := ⟨a⟩
    exact_mod_cast Fintype.card_ne_zero
  calc
    _ = (((Fintype.card I : ℝ) * (Fintype.card I : ℝ)⁻¹) *
      (mean w (fun x => indicator s a x * stableCount s x) *
      (mean w (indicator s a))⁻¹ * (mean w (indicator s a))⁻¹ *
      (Fintype.card I : ℝ)⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn]; ring
end Model

/-- A uniform factorial-product estimate on a smaller square-root cutoff.
No log approximation is required for this version. -/
theorem factorialProduct (n : ℝ) (hn : 0 < n) (m : ℕ) (hm : (m : ℝ) ≤ n) :
    1 - (m : ℝ)^2 / n ≤ ∏ j ∈ Finset.range m, (n - j) / (n + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : (m : ℝ) ≤ n := by push_cast at hm; linarith
    have hpos : 0 < n + m := by positivity
    have hr : 0 ≤ (n-m)/(n+m) := div_nonneg (sub_nonneg.mpr hm') hpos.le
    rw [Finset.prod_range_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih hm') hr)
    push_cast
    have hd (t : ℝ) : 1 - t / n = (n - t) / n := by
      rw [sub_div, div_self hn.ne']
    rw [hd, hd, div_mul_div_comm, div_le_div_iff₀ hn (mul_pos hn hpos)]
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have h1 : 0 ≤ n * (m : ℝ) ^ 2 := by positivity
    have h2 : 0 ≤ n * (m : ℝ) ^ 3 := by positivity
    nlinarith

/-- Quantitative ratio estimate from the paper's upper bound on the mean
and lower bound on the conditional mean, plus its size-bias identity. -/
theorem ratio_lower {M Q H R n c C : ℝ}
    (hn : 0 ≤ n) (hM : 0 < M) (hR : 0 < R) (hc : 0 < c) (hC : 0 < C)
    (upper : M ≤ C * R) (lower : c * min (R^2) n ≤ H)
    (sizeBias : Q / M^2 = H / M) :
    (c / C) * min R (n / R) ≤ Q / M^2 := by
  rw [sizeBias, le_div_iff₀ hM]
  have hmin : min R (n / R) * R = min (R^2) n := by
    by_cases h : R ≤ n / R
    · rw [min_eq_left h, min_eq_left (by simpa [sq] using (le_div_iff₀ hR).mp h), sq]
    · rw [min_eq_right (le_of_not_ge h), min_eq_right (by
        simpa [sq] using (div_le_iff₀ hR).mp (le_of_not_ge h)), div_mul_cancel₀ _ hR.ne']
  have h := le_min hR.le (div_nonneg hn hR.le)
  calc
    _ ≤ (c/C) * min R (n / R) * (C * R) :=
      mul_le_mul_of_nonneg_left upper (mul_nonneg (div_nonneg hc.le hC.le) h)
    _ = (c/C*C) * (min R (n / R) * R) := by ring
    _ ≤ H := by rw [div_mul_cancel₀ _ hC.ne', hmin]; exact lower

/-- Expression of divergence without filter notation. -/
def GoesToInfinity (a : ℕ → ℝ) := ∀ t : ℝ, ∃ N : ℕ, ∀ n ≥ N, t ≤ a n

/-- Both scales diverging, together with the quantitative bounds eventually,
implies divergence of the normalized second moment. -/
theorem ratio_diverges (M Q H R : ℕ → ℝ) (c C : ℝ) (hc : 0 < c) (hC : 0 < C)
    (growR : GoesToInfinity R)
    (growOther : GoesToInfinity (fun n => (n : ℝ) / R n))
    (est : ∃ B : ℕ, ∀ n ≥ B, 0 < M n ∧ 0 < R n ∧ M n ≤ C * R n ∧
      c * min ((R n)^2) n ≤ H n ∧ Q n / (M n)^2 = H n / M n) :
    GoesToInfinity (fun n => Q n / (M n)^2) := by
  intro t
  have hp := div_pos hc hC
  obtain ⟨A, hA⟩ := growR (t / (c/C))
  obtain ⟨D, hD⟩ := growOther (t / (c/C))
  obtain ⟨B, hB⟩ := est
  refine ⟨max B (max A D), ?_⟩
  intro n hn
  have hAD := le_trans (le_max_right B (max A D)) hn
  obtain ⟨hM,hR,hu,hl,he⟩ := hB n (le_trans (le_max_left _ _) hn)
  have hm := le_min (hA n (le_trans (le_max_left _ _) hAD))
    (hD n (le_trans (le_max_right _ _) hAD))
  have ht := (div_le_iff₀ hp).mp hm
  rw [mul_comm] at ht
  exact ht.trans (ratio_lower (Nat.cast_nonneg _) hM hR hc hC hu hl he)
end PittelMoments
#print axioms PittelMoments.moment_ratio
#print axioms PittelMoments.factorialProduct
#print axioms PittelMoments.ratio_lower
#print axioms PittelMoments.ratio_diverges
