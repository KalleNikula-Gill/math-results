import LongCycle.ResidueAsymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section
namespace LongCycle
open Complex Filter
open scoped Topology

def angularValue (n k : ℕ) (s : ℝ) : ℝ := ‖pole s 0‖^n*scaledValue n k s/(n.factorial:ℝ)

theorem sin_principalAngle_pos (s : ℝ) : 0<Real.sin (principalAngle s) := by
  rw [principalAngle,Real.sin_pi_div_two_sub]
  exact Real.cos_pos_of_mem_Ioo ⟨Real.neg_pi_div_two_lt_arctan _,Real.arctan_lt_pi_div_two _⟩

theorem middle_value_error_tendsto (m : ℕ) (hm : 1≤m) {s : ℝ} (hs : 0≤s) :
    Tendsto (fun n : ℕ => angularValue n (m+1) s -
      2*‖poleAmplitude (m+1) s 0‖*Real.cos (principalPhase n m s)) atTop (𝓝 0) := by
  have decay := principal_error_decay (m+1) (by omega) s 1 (by norm_num) (by simpa using principal_distance_lt s)
  have h := Complex.continuous_re.continuousAt.tendsto.comp decay
  simpa [Function.comp_def,angularValue,principalContribution_cos _ _ s hs,←Complex.ofReal_pow,
    ←Complex.ofReal_mul,←Complex.ofReal_div,←Complex.ofReal_natCast] using h

/-- For each fixed pair of parameters the actual functions eventually satisfy
both value and consecutive-degree sign-test error bounds with V=W=1/2. -/
theorem middle_comparison_fixed (m : ℕ) (hm : 1≤m) {s : ℝ} (hs : 0≤s) :
    let H := 2*‖poleAmplitude (m+1) s 0‖
    let θ := principalAngle s
    ∀ᶠ n : ℕ in atTop,
      |angularValue n (m+1) s/H-Real.cos (principalPhase n m s)|<1/2 ∧
      |(angularValue (n+1) (m+1) s-Real.cos θ*angularValue n (m+1) s)/(H*Real.sin θ)+
        Real.sin (principalPhase n m s)|<1/2 := by
  let H := 2*‖poleAmplitude (m+1) s 0‖
  let θ := principalAngle s
  let Z (n : ℕ) := angularValue n (m+1) s
  let φ (n : ℕ) := principalPhase n m s
  let e (n : ℕ) := Z n-H*Real.cos (φ n)
  have he : Tendsto e atTop (𝓝 0) := middle_value_error_tendsto m hm hs
  have hp : H≠0 := mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr (poleAmplitude_ne_zero _ _ _))
  have ht := (sin_principalAngle_pos s).ne'
  have h₁ : Tendsto (fun n => e n/H) atTop (𝓝 0) := by simpa using he.div_const H
  have h₂ : Tendsto (fun n => (e (n+1) - Real.cos θ*e n)/(H*Real.sin θ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((he.comp (tendsto_add_atTop_nat 1)).sub (he.const_mul (Real.cos θ))).div_const (H*Real.sin θ)
  have h₁' := h₁.abs.eventually_lt_const (by norm_num : |(0:ℝ)|<1/2)
  have h₂' := h₂.abs.eventually_lt_const (by norm_num : |(0:ℝ)|<1/2)
  filter_upwards [h₁',h₂'] with n a b
  have shift : φ (n+1)=φ n+θ := by simp only [φ,θ,principalPhase,Nat.cast_add,Nat.cast_one]; ring
  constructor
  · change |Z n/H-Real.cos (φ n)|<1/2
    convert a using 2; dsimp [e]; field_simp
  · change |(Z (n+1)-Real.cos θ*Z n)/(H*Real.sin θ)+Real.sin (φ n)|<1/2
    convert b using 2
    dsimp only [e]
    rw [shift,Real.cos_add]
    field_simp [hp,show Real.sin θ≠0 from ht]; ring

/-- At a square-root scale the secondary pole has a positive limiting weight.
The power here is squared, so the formula avoids a square root of the limit. -/
theorem secondary_power_sqrt (c : ℝ) (hc : 0<c) :
    Tendsto (fun n : ℕ => (‖pole (c*Real.sqrt n) 0‖/‖pole (c*Real.sqrt n) (-1)‖)^(2*n))
      atTop (𝓝 (Real.exp (-8*Real.pi^2/c^2))) := by
  have h := (Real.tendsto_one_add_div_pow_exp (Real.pi^2/c^2)).div
    (Real.tendsto_one_add_div_pow_exp (9*Real.pi^2/c^2)) (Real.exp_ne_zero _)
  rw [←Real.exp_sub,show Real.pi^2/c^2-9*Real.pi^2/c^2 = -8*Real.pi^2/c^2 by ring] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have nn : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have num := radius_sq (c*Real.sqrt n)
  have den : ‖pole (c*Real.sqrt n) (-1)‖^2=(c*Real.sqrt n)^2+9*Real.pi^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply,pole]; ring
  change (1+Real.pi^2/c^2/(n:ℝ))^n/(1+9*Real.pi^2/c^2/(n:ℝ))^n = _
  rw [pow_mul,div_pow,num,den,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n),←div_pow]
  congr 1
  field_simp [hc.ne',nn]

end LongCycle
