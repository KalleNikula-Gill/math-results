import LongCycle.Reflection
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace LongCycle
open Polynomial Filter
open scoped Topology

def negativeCoordinate (s : ℝ) : ℝ := -Real.exp (-s)

theorem coordinate_strictMono : StrictMono negativeCoordinate := by
  intro x y h
  exact neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg h))

theorem coordinate_range : Set.range negativeCoordinate = Set.Iio 0 := by
  ext t
  constructor
  · rintro ⟨s,rfl⟩
    exact neg_neg_of_pos (Real.exp_pos _)
  · intro ht
    refine ⟨-Real.log (-t),?_⟩
    simp only [negativeCoordinate,neg_neg,Real.exp_log (show 0 < -t from neg_pos.mpr ht)]

theorem scaled_root_iff {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) (s : ℝ) :
    scaledValue n k s = 0 ↔ (normalizedE n k).IsRoot (negativeCoordinate s) := by
  have h : negativeCoordinate s < 0 := neg_neg_of_pos (Real.exp_pos _)
  change (realE n k).eval (negativeCoordinate s)/(1-negativeCoordinate s)^n = 0 ↔ _
  rw [(shape_all_sizes n k hk hkn).1,eval_mul,eval_X]
  simp [div_eq_zero_iff, IsRoot,h.ne,(by linarith : 1-negativeCoordinate s ≠ 0)]

theorem scaled_eventually_negative {n k : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n) :
    ∀ᶠ s in atTop, scaledValue n k s < 0 := by
  have ht : Tendsto negativeCoordinate atTop (𝓝 0) := by
    simpa [negativeCoordinate] using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  let q := normalizedE n k
  have h₀ : q.eval 0 = 1 := by rw [←coeff_zero_eq_eval_zero]; exact (shape_all_sizes n k hk hkn).2.1
  have hv := (q.differentiable.continuous.continuousAt.tendsto.comp ht)
  change Tendsto (fun s => q.eval (negativeCoordinate s)) atTop (𝓝 (q.eval 0)) at hv
  rw [h₀] at hv
  filter_upwards [hv.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with s hs
  have h : negativeCoordinate s < 0 := neg_neg_of_pos (Real.exp_pos _)
  change (realE n k).eval (negativeCoordinate s)/(1-negativeCoordinate s)^n < 0
  rw [(shape_all_sizes n k hk hkn).1,eval_mul,eval_X]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h hs) (pow_pos (by linarith) _)

end LongCycle
