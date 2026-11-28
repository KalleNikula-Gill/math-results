import LongCycle.SmallContourBounds

noncomputable section
namespace LongCycle.SmallContour
set_option maxRecDepth 8000

private theorem choose_cell (rs : List Cell) (s : ℝ) (hi : s≤20)
    (good : rs.all valid = true) (start : ℕ) (cover : covers rs start = true)
    (hl : (start:ℝ)/1000≤s) (strict : start=0 ∨ (start:ℝ)/1000<s) :
    ∃ r : Cell, valid r = true ∧ (sl r:ℝ)≤s ∧ s≤(sh r:ℝ) := by
  induction rs generalizing start with
  | nil =>
    simp only [covers,beq_iff_eq] at cover
    subst start
    rcases strict with h | h <;> norm_num at *
    linarith
  | cons r rs ih =>
    simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cover
    simp only [List.all_cons,Bool.and_eq_true] at good
    by_cases right : s≤(sh r:ℝ)
    · refine ⟨r,good.1,?_,right⟩
      unfold sl; push_cast
      rwa [cover.1.1]
    · have next : (r.b:ℝ)/1000 < s := by
        simpa only [sh,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using lt_of_not_ge right
      exact ih good.2 r.b cover.2 next.le (Or.inr next)

private theorem exponential_ceiling (r : Cell) :
    Real.exp (2*(mval r:ℝ)) ≤ (emax r:ℝ) := by
  have logBound := Real.le_log_one_add_of_nonneg (by norm_num : (0:ℝ)≤2/99)
  norm_num at logBound
  have base := (Real.exp_le_exp.mpr logBound).trans_eq
    (Real.exp_log (by norm_num : (0:ℝ)<101/99))
  have p := pow_le_pow_left₀ (Real.exp_pos _).le base r.bound
  rw [←Real.exp_nat_mul] at p
  unfold mval emax
  push_cast
  convert p using 1
  congr 1
  ring

/-- This certificate bounds the actual polynomial of short cycles on the disk
up to 6R/5. The two numerical conclusions give the direct contour remainder
majorant and the possible secondary pole pair in the candidate argument. -/
theorem conclusion_of_cells (data_valid : cells.all valid = true) (data_covers : covers cells 0 = true) {k n : ℕ} {s : ℝ}
    (hk : k≤10) (hs : 0≤s) (hu : s≤2*k) (hn : 256≤n) :
    ∃ M : ℝ, 0≤M ∧
      (∀ z : ℂ, ‖z‖≤(6/5:ℝ)*‖pole s 0‖ →
        ‖((truncatedCycles k s).map Complex.ofRealHom).eval z‖ ≤ M) ∧
      11*‖pole s 0‖^2/Real.pi*Real.exp (2*M)*(10/11:ℝ)^n < 33/1000 ∧
      (8*Real.pi^2≤11/25*‖pole s 0‖^2 →
        3*Real.exp (2*M)*(‖pole s 0‖^2/(‖pole s 0‖^2+8*Real.pi^2))^128 < 1/10^8) := by
  have h20 : s≤20 := by
    have h : (k:ℝ)≤10 := by exact_mod_cast hk
    linarith
  obtain ⟨r,good,hl,hu'⟩ := choose_cell cells s h20 data_valid 0 data_covers (by simpa using hs) (Or.inl rfl)
  have re := (radius_le good hs hu').1
  have pe := exponential_ceiling r
  have pp : (157/50:ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
  have rg : (0:ℝ)≤(rsq r:ℝ) := (sq_nonneg _).trans re
  have ep : (0:ℝ)≤(emax r:ℝ) := (Real.exp_pos _).le.trans pe
  obtain ⟨_,_,_,_,_,_,_,err,far⟩ := of_decide_eq_true good
  refine ⟨(mval r:ℝ),by unfold mval; push_cast; positivity,fun z hz => poly_enclosed good hl hu' hk hz,?_,?_⟩
  · have bound : 11*‖pole s 0‖^2/Real.pi ≤ 11*(rsq r:ℝ)/(157/50) :=
      div_le_div₀ (mul_nonneg (by norm_num) rg) (by linarith only [re]) (by norm_num) pp
    have decay := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤10/11) (by norm_num : (10/11:ℝ)≤1) hn
    have pos : (0:ℝ) ≤ 11*(rsq r:ℝ)/(157/50) := div_nonneg (mul_nonneg (by norm_num) rg) (by norm_num)
    have b₁ := mul_le_mul bound pe (Real.exp_pos _).le pos
    have b₂ := mul_le_mul b₁ decay (pow_nonneg (by norm_num : (0:ℝ)≤10/11) _) (mul_nonneg pos ep)
    apply lt_of_le_of_lt b₂
    have he := (Rat.cast_lt (K := ℝ)).mpr err
    push_cast at he
    exact he
  · intro sector
    have ps := (sq_le_sq₀ (by norm_num) Real.pi_pos.le).mpr pp
    have compat : 8*(157/50:ℝ)^2 ≤ 11/25*(rsq r:ℝ) := by linarith only [ps,sector,re]
    have hf := far ((Rat.cast_le (K := ℝ)).mp (by push_cast; exact compat))
    have dp : 0 < ‖pole s 0‖^2+8*Real.pi^2 := by positivity
    have dq : (0:ℝ) < (rsq r:ℝ)+8*(157/50)^2 := by linarith
    have frac : ‖pole s 0‖^2/(‖pole s 0‖^2+8*Real.pi^2) ≤
        (rsq r:ℝ)/((rsq r:ℝ)+8*(157/50)^2) := by
      apply (div_le_div_iff₀ dp dq).2
      nlinarith only [mul_le_mul_of_nonneg_right re (show (0:ℝ)≤8*(157/50)^2 by norm_num),
        mul_le_mul_of_nonneg_left ps (mul_nonneg (by norm_num : (0:ℝ)≤8) rg)]
    have powers := pow_le_pow_left₀ (div_nonneg (sq_nonneg _) dp.le) frac 128
    apply lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left pe (by norm_num : (0:ℝ)≤3))
      powers (pow_nonneg (div_nonneg (sq_nonneg _) dp.le) _) (mul_nonneg (by norm_num) ep))
    have he := (Rat.cast_lt (K := ℝ)).mpr hf
    push_cast at he
    exact he

end LongCycle.SmallContour

