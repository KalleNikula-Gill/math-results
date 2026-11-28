import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace LongCycle

/-- A normalized pole w_r=(cos θ+i r sin θ)⁻¹ satisfies the difference
bound used before summing secondary pole contributions. -/
theorem pole_difference_bound (θ r : ℝ) (hr : 1 ≤ |r|) (hs : 0 ≤ Real.sin θ) :
    ‖((Real.cos θ:ℂ) + (r*Real.sin θ:ℝ)*Complex.I)⁻¹ - (Real.cos θ:ℂ)‖ ≤ |r| * Real.sin θ := by
  let c := Real.cos θ
  let h := Real.sin θ
  let z : ℂ := ⟨c,r*h⟩
  have htrig : c^2+h^2=1 := by dsimp [c,h]; linarith [Real.sin_sq_add_cos_sq θ]
  have hr2 : 1 ≤ r^2 := by nlinarith [sq_abs r, mul_nonneg (sub_nonneg.mpr hr) (by positivity : 0 ≤ |r| + 1)]
  have hsq : Complex.normSq z = c^2+(r*h)^2 := by simp [z,Complex.normSq_apply,pow_two]
  have hp : 0 < Complex.normSq z := by rw [hsq]; nlinarith [mul_nonneg (sub_nonneg.mpr hr2) (sq_nonneg h)]
  have hz : z ≠ 0 := fun e => hp.ne' (Complex.normSq_eq_zero.mpr e)
  have hau : ((c:ℂ) + (r*h:ℝ)*Complex.I) = z := by apply Complex.ext <;> simp [z]
  change ‖((c:ℂ) + (r*h:ℝ)*Complex.I)⁻¹ - (c:ℂ)‖ ≤ |r| * h
  rw [hau,show z⁻¹ - (c:ℂ) = (1-(c:ℂ)*z)/z by field_simp]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) hs)).mp
  rw [Complex.sq_norm,Complex.normSq_div,div_le_iff₀ hp,hsq]
  have hnum : Complex.normSq (1-(c:ℂ)*z) = (1-c^2)^2 + (c*r*h)^2 := by
    simp [Complex.normSq_apply,z]; ring
  rw [hnum,show 1-c^2 = h^2 by linarith]
  change (h^2)^2+(c*r*h)^2 ≤ (|r| * h)^2*(c^2+(r*h)^2)
  rw [mul_pow (|r|) h,sq_abs]
  have hl : 1 ≤ (r^2)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr2) (by positivity : 0 ≤ r^2+1)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg (h^2))]

end LongCycle
