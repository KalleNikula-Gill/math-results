import LongCycle.SmallContourData

noncomputable section
namespace LongCycle.SmallContour
open Polynomial LongCycle.Finite
set_option maxRecDepth 8000

private theorem mul_bounds {l u x a b y : ℝ} (hx : 0≤x) (hl : l≤x) (hu : x≤u)
    (ha : a≤y) (hb : y≤b) :
    min (l*a) (u*a) ≤ x*y ∧ x*y ≤ max (l*b) (u*b) := by
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left ha hx)
    by_cases h : 0≤a
    · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_right hl h)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right hu (le_of_not_ge h))
  · apply le_trans (mul_le_mul_of_nonneg_left hb hx)
    by_cases h : 0≤b
    · exact (mul_le_mul_of_nonneg_right hu h).trans (le_max_right ..)
    · exact (mul_le_mul_of_nonpos_right hl (le_of_not_ge h)).trans (le_max_left ..)

theorem enclose_spec (p : List ℤ) (l u : ℚ) {x : ℝ}
    (hx : 0≤x) (hl : (l:ℝ)≤x) (hu : x≤(u:ℝ)) :
    ((enclose l u p).1:ℝ) ≤ (ofCoeffs p).eval (-x) ∧
    (ofCoeffs p).eval (-x) ≤ ((enclose l u p).2:ℝ) := by
  induction p with
  | nil => simp [enclose,ofCoeffs]
  | cons c p ih =>
    have h := mul_bounds hx hl hu ih.1 ih.2
    simp only [enclose,ofCoeffs,eval_add,eval_C,eval_mul,eval_X]
    push_cast
    constructor <;> linarith only [h.1,h.2]

private theorem actual_row (j : ℕ) (hj : 2≤j) (h9 : j≤9) :
    ofCoeffs (coeffs j) = realE j j := by
  have h := seeds_model seeds_checked j hj h9
  ext i
  rw [ofCoeffs_coeff]
  simp only [coeffs,if_neg (by omega : j≠1),Array.getElem?_toList,realE,Polynomial.coeff_map]
  exact congrArg (fun z : ℤ => (z:ℝ)) (h i)

theorem kernel_eval (j : ℕ) (hj : 0<j) (h9 : j≤9) (s : ℝ) :
    cycleKernel j s =
      (ofCoeffs (coeffs j)).eval (-Real.exp (-s)) / (1+Real.exp (-s))^j := by
  by_cases h : j=1
  · subst j
    simp [cycleKernel,negativeCoordinate,coeffs,ofCoeffs]
  · rw [cycleKernel,if_neg h,actual_row j (by omega) h9]
    simp [scaledValue]

theorem x_bracket {r : Cell} (good : valid r = true) {s : ℝ}
    (hl : (sl r:ℝ)≤s) (hu : s≤(sh r:ℝ)) :
    (xl r:ℝ) ≤ Real.exp (-s) ∧ Real.exp (-s) ≤ (xh r:ℝ) := by
  obtain ⟨_,h20,_,lo,hi,_⟩ := of_decide_eq_true good
  have sl0 : (0:ℝ)≤(sl r:ℝ) := by unfold sl; push_cast; positivity
  have sh0 : (0:ℝ)≤(sh r:ℝ) := by unfold sh; push_cast; positivity
  have sh20 : (sh r:ℝ) ≤ 20 := by
    unfold sh; push_cast
    exact (div_le_iff₀ (by norm_num)).2 (by exact_mod_cast h20)
  have L : (xl r:ℝ) ≤ (1-(sh r:ℝ)/256)^256 := by exact_mod_cast lo
  have U : (1:ℝ)/(1+(sl r:ℝ)/256)^256 ≤ (xh r:ℝ) := by exact_mod_cast hi
  have l := pow_le_pow_left₀ (by linarith : 0≤1-(sh r:ℝ)/256)
    (show 1-(sh r:ℝ)/256 ≤ Real.exp (-(sh r:ℝ)/256) by linarith [Real.add_one_le_exp (-(sh r:ℝ)/256)]) 256
  have u := pow_le_pow_left₀ (by linarith : 0≤1+(sl r:ℝ)/256)
    (show 1+(sl r:ℝ)/256 ≤ Real.exp ((sl r:ℝ)/256) by linarith [Real.add_one_le_exp ((sl r:ℝ)/256)]) 256
  rw [←Real.exp_nat_mul] at l u
  rw [show ((256:ℕ):ℝ)*(-(sh r:ℝ)/256) = -(sh r:ℝ) by push_cast; ring] at l
  rw [show ((256:ℕ):ℝ)*((sl r:ℝ)/256) = (sl r:ℝ) by push_cast; ring] at u
  constructor
  · apply L.trans (l.trans ?_)
    exact Real.exp_le_exp.mpr (by linarith)
  · apply le_trans _ U
    rw [Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact u.trans (Real.exp_le_exp.mpr hl)

theorem radius_le {r : Cell} (good : valid r = true) {s : ℝ} (h0 : 0≤s) (hu : s≤(sh r:ℝ)) :
    ‖pole s 0‖^2 ≤ (rsq r:ℝ) ∧ (6/5:ℝ)*‖pole s 0‖ ≤ (rad r:ℝ) := by
  obtain ⟨_,_,_,_,_,bound,_⟩ := of_decide_eq_true good
  have pi : Real.pi ≤ 355/113 := by linarith [Real.pi_lt_d20]
  have sq : ‖pole s 0‖^2 ≤ (rsq r:ℝ) := by
    rw [radius_sq]
    unfold rsq
    push_cast
    exact add_le_add ((sq_le_sq₀ h0 (h0.trans hu)).mpr hu)
      ((sq_le_sq₀ Real.pi_pos.le (by norm_num)).mpr pi)
  refine ⟨sq,?_⟩
  apply (sq_le_sq₀ (by positivity) (by unfold rad; push_cast; positivity)).mp
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_left sq (by positivity)).trans
  have bw := (Rat.cast_le (K := ℝ)).mpr bound
  push_cast at bw
  exact bw

private theorem term_abs {r : Cell} {x : ℝ} (hx : 0≤x)
    (hl : (xl r:ℝ)≤x) (hu : x≤(xh r:ℝ)) (j : Nat) :
    |(ofCoeffs (coeffs j)).eval (-x)| ≤ (amplitude r j:ℝ) := by
  have h := enclose_spec (coeffs j) (xl r) (xh r) hx hl hu
  unfold amplitude
  push_cast
  apply abs_le.mpr
  constructor
  · exact le_trans (neg_le_neg (le_max_left ..)) (by simpa only [neg_neg] using h.1)
  · exact h.2.trans (le_max_right ..)

theorem poly_enclosed {r : Cell} (good : valid r = true) {s : ℝ}
    (hl : (sl r:ℝ)≤s) (hu : s≤(sh r:ℝ)) {k : ℕ} (hk : k≤10) {z : ℂ}
    (hz : ‖z‖≤(6/5:ℝ)*‖pole s 0‖) :
    ‖((truncatedCycles k s).map Complex.ofRealHom).eval z‖ ≤ (mval r:ℝ) := by
  have h0 : 0≤s := le_trans (by unfold sl; push_cast; positivity) hl
  have hr := hz.trans (radius_le good h0 hu).2
  obtain ⟨l,u⟩ := x_bracket good hl hu
  let x := Real.exp (-s)
  have xp : 0<x := Real.exp_pos _
  have lp : (0:ℝ)≤(xl r:ℝ) := by unfold xl; push_cast; positivity
  have rp : (0:ℝ)≤(rad r:ℝ) := by unfold rad; push_cast; positivity
  have a (j : Nat) := term_abs xp.le l u j
  have ap (j : Nat) : (0:ℝ)≤(amplitude r j:ℝ) := (abs_nonneg _).trans (a j)
  have tp (j : Nat) : (0:ℝ)≤(term r j:ℝ) := by
    unfold term; push_cast
    exact div_nonneg (mul_nonneg (ap _) (pow_nonneg (div_nonneg rp (by linarith)) _)) (by positivity)
  let f (j : ℕ) := if j=0 then (0:ℂ) else (cycleKernel j s : ℂ)*z^j/(j.factorial:ℂ)
  have eq : ((truncatedCycles k s).map Complex.ofRealHom).eval z = ∑ j ∈ Finset.range k, f j := by
    simp only [truncatedCycles,Polynomial.map_sum,Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h : j=0 <;> simp [f,h,Polynomial.eval_monomial,div_mul_eq_mul_div]
  have single (j : Nat) (hj : j∈Finset.range k) : ‖f j‖ ≤ (term r j:ℝ) := by
    by_cases h : j=0
    · simpa [f,h] using tp 0
    have bound := a j
    have den : (0:ℝ)<1+(xl r:ℝ) := by linarith
    have denx : 0<1+x := by linarith
    have frac : ‖z‖/(1+x) ≤ (rad r:ℝ)/(1+(xl r:ℝ)) :=
      div_le_div₀ rp hr den (by change 1+(xl r:ℝ)≤1+Real.exp (-s); linarith)
    simp only [f,if_neg h,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_natCast]
    rw [kernel_eval j (by omega) (by have := Finset.mem_range.mp hj; omega) s]
    change |(ofCoeffs (coeffs j)).eval (-x) / (1+x)^j| * ‖z‖^j / _ ≤ _
    rw [abs_div,abs_of_pos (pow_pos denx _)]
    unfold term; push_cast
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_mul_eq_mul_div,mul_div_assoc,←div_pow]
    exact mul_le_mul bound (pow_le_pow_left₀ (div_nonneg (norm_nonneg _) denx.le) frac _)
      (pow_nonneg (div_nonneg (norm_nonneg _) denx.le) _) (ap _)
  rw [eq]
  apply (norm_sum_le ..).trans ((Finset.sum_le_sum single).trans ?_)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    (fun i _ _ => tp i)
  apply h.trans
  obtain ⟨_,_,_,_,_,_,hb,_⟩ := of_decide_eq_true good
  exact_mod_cast hb

end LongCycle.SmallContour

