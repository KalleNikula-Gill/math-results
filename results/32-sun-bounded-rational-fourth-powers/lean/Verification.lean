import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace SunFourthPowers
def U (t s : Rat) := 2*t^2*(1+2*s)
def V (t s : Rat) := t^2*(8*s-1/4)
def X (t s : Rat) := t^2*(8*s+1/4)
def Y (t s : Rat) := 2*t^2*(2*s-1)

theorem norrie_scaled (t s : Rat) :
    U t s ^4 + V t s ^4 - X t s ^4 - Y t s ^4 = 255 * t^8 * s := by
  unfold U V X Y
  grind

theorem central_ratio :
    (X 1 (1/8)^4 + Y 1 (1/8)^4) / (255*(1/8)) = 1921/8160 ∧
    (1921/8160 : Rat) < 1/4 := by native_decide

theorem explicit_selector_bound :
    (((5/4 : Rat)^4+(377/250 : Rat)^4)/(255*(123/1000 : Rat))) < 1/4 := by
  native_decide

#print axioms norrie_scaled
#print axioms central_ratio
#print axioms explicit_selector_bound

theorem bounded_fourth_powers (n : ℚ) (hn : 0 < n) :
    ∃ u v x y : ℚ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ x ∧ 0 ≤ y ∧
      n = u^4 + v^4 - x^4 - y^4 ∧ x^4+y^4 < n/4 := by
  let a : ℝ := 8*(n:ℝ)/255
  let b : ℝ := 1000*(n:ℝ)/(255*123)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a < b := by dsimp [a,b]; linarith
  have hb : 0 < b := ha.trans hab
  have hr : a^(1/8:ℝ) < b^(1/8:ℝ) := Real.rpow_lt_rpow ha.le hab (by norm_num)
  obtain ⟨t,ht1,ht2⟩ := exists_rat_btwn hr
  have ht0 : 0 < (t:ℝ) := (Real.rpow_pos_of_pos ha _).trans ht1
  have ht : 0 < t := by exact_mod_cast ht0
  have root8 (z : ℝ) (hz : 0 ≤ z) : (z^(1/8:ℝ))^(8:ℕ) = z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]
    norm_num
  have hlow : a < (t:ℝ)^8 := by
    rw [← root8 a ha.le]
    exact pow_lt_pow_left₀ ht1 (Real.rpow_nonneg ha.le _) (by decide)
  have hupp : (t:ℝ)^8 < b := by
    rw [← root8 b hb.le]
    exact pow_lt_pow_left₀ ht2 ht0.le (by decide)
  have hqlo : (8*n/255 : ℚ) < t^8 := by
    dsimp [a] at hlow
    exact_mod_cast hlow
  have hqhi : t^8 < (1000*n/(255*123) : ℚ) := by
    dsimp [b] at hupp
    exact_mod_cast hupp
  let s : ℚ := n / (255*t^8)
  have ht2pos : 0 < t^2 := by positivity
  have ht8pos : 0 < t^8 := by positivity
  have hd : 0 < 255*t^8 := by positivity
  have hslo : 123/1000 < s := by
    apply (lt_div_iff₀ hd).2
    linarith
  have hshi : s < 1/8 := by
    apply (div_lt_iff₀ hd).2
    linarith
  have hscale : 255*t^8*s = n := by
    dsimp [s]
    field_simp
  refine ⟨U t s,V t s,X t s,-Y t s,?_,?_,?_,?_,?_,?_⟩
  · dsimp [U]; positivity
  · dsimp [V]; exact mul_nonneg ht2pos.le (by linarith)
  · dsimp [X]; exact mul_nonneg ht2pos.le (by linarith)
  · have hy : 0 ≤ 2*t^2*(1-2*s) := by
      exact mul_nonneg (by positivity) (by linarith)
    unfold Y
    linear_combination hy
  · have H := norrie_scaled t s
    rw [hscale] at H
    linear_combination -H
  have hX : (8*s+1/4)^4 ≤ (5/4:ℚ)^4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hY : (2-4*s)^4 ≤ (377/250:ℚ)^4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hc : (5/4:ℚ)^4 + (377/250:ℚ)^4 < 255*s/4 := by
    norm_num
    linarith
  calc
    X t s ^4 + (-Y t s)^4 = t^8*((8*s+1/4)^4+(2-4*s)^4) := by
      unfold X Y
      ring
    _ ≤ t^8*((5/4)^4+(377/250)^4) :=
      mul_le_mul_of_nonneg_left (add_le_add hX hY) ht8pos.le
    _ < t^8*(255*s/4) := mul_lt_mul_of_pos_left hc ht8pos
    _ = n/4 := by linear_combination hscale/4

#print axioms bounded_fourth_powers
end SunFourthPowers
