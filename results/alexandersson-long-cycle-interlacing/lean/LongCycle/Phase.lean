import LongCycle.RootSigns
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace LongCycle

/-- The cancellation estimate in the central region forces the next row to
have the opposite sign from sin φ at a root of the current row. -/
theorem phase_comparison {z next H θ φ V W : ℝ}
    (hm : 0 < H) (ht : 0 < Real.sin θ)
    (hv : |z/H - Real.cos φ| ≤ V)
    (hw : |(next - Real.cos θ * z)/(H * Real.sin θ) + Real.sin φ| ≤ W)
    (hunit : V^2 + W^2 < 1) (hz : z = 0) :
    next * Real.sin φ < 0 := by
  subst z
  simp only [zero_div, zero_sub, abs_neg] at hv
  simp only [mul_zero, sub_zero] at hw
  have hV : 0 ≤ V := (abs_nonneg _).trans hv
  have hW : 0 ≤ W := (abs_nonneg _).trans hw
  have hcos : (Real.cos φ)^2 ≤ V^2 := by
    simpa [sq_abs] using (sq_le_sq' (by linarith [abs_nonneg (Real.cos φ)] : -V ≤ |Real.cos φ|) hv)
  have hsin : W < |Real.sin φ| := by
    by_contra! h
    have hh : (Real.sin φ)^2 ≤ W^2 := by
      simpa [sq_abs] using (sq_le_sq' (by linarith [abs_nonneg (Real.sin φ)] : -W ≤ |Real.sin φ|) h)
    linarith [Real.sin_sq_add_cos_sq φ]
  have hp := mul_pos hm ht
  rcases le_or_gt 0 (Real.sin φ) with h | h
  · rw [abs_of_nonneg h] at hsin
    have hneg : next / (H * Real.sin θ) < 0 := by linarith [(abs_le.mp hw).2]
    have hn : next < 0 := by simpa using (div_lt_iff₀ hp).mp hneg
    exact mul_neg_of_neg_of_pos hn (hW.trans_lt hsin)
  · rw [abs_of_neg h] at hsin
    have hpos : 0 < next / (H * Real.sin θ) := by linarith [(abs_le.mp hw).1]
    have hn : 0 < next := by simpa using (lt_div_iff₀ hp).mp hpos
    exact mul_neg_of_pos_of_neg hn h

end LongCycle
