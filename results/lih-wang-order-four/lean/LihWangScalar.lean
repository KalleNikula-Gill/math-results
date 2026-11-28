import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace LihWangOrderFour

variable {R : Type*}

theorem scalar_factor_lower_bound
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (s V C P : R) (hs : 0 ≤ s)
    (hC : V ^ 2 ≤ V + 4 * C) (hP : -(V ^ 2) / 28 ≤ P) :
    (1 - 2 * s) * (V / 48 + (1 + 3 * s) * V ^ 2 / 168) ≤
      V / 16 + (1 + s) * C / 6 + (1 + s + s ^ 2) * P := by
  have h₁ : 0 ≤ (1 + s) / 24 := div_nonneg (by linarith) (by norm_num)
  have h₂ : 0 ≤ 1 + s + s ^ 2 := by positivity
  have h₃ := mul_nonneg h₁ (sub_nonneg.mpr hC)
  have h₄ := mul_nonneg h₂ (sub_nonneg.mpr hP)
  linarith only [h₃, h₄]

theorem scalar_permanent_gap
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (s V C P : R) (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) (hV : 0 ≤ V)
    (hC : V ^ 2 ≤ V + 4 * C) (hP : -(V ^ 2) / 28 ≤ P) :
    V * s ^ 2 / 16 + C * s ^ 3 / 6 + P * s ^ 4 ≤
      s * (V / 16 + C / 6 + P) := by
  have hfac : 0 ≤ 1 - 2 * s := by linarith
  have hfac' : 0 ≤ 1 - s := by linarith
  have inner : 0 ≤ V / 48 + (1 + 3 * s) * V ^ 2 / 168 := add_nonneg (div_nonneg hV (by norm_num)) (div_nonneg (mul_nonneg (by linarith) (sq_nonneg V)) (by norm_num))
  have h := (mul_nonneg hfac inner).trans (scalar_factor_lower_bound s V C P hs hC hP)
  have gap := mul_nonneg (mul_nonneg hs hfac') h
  linarith only [gap]
end LihWangOrderFour

#print axioms LihWangOrderFour.scalar_factor_lower_bound
#print axioms LihWangOrderFour.scalar_permanent_gap
