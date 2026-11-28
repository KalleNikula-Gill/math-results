import LongCycle.ComplexGenerator
import LongCycle.SmallSlope

noncomputable section
namespace LongCycle
open Polynomial Complex Real
open scoped BigOperators ComplexConjugate

theorem principalAngle_arg {s : ℝ} (hs : 0≤s) : principalAngle s = (pole s 0).arg := by
  rcases eq_or_lt_of_le hs with e | hp
  · subst s; simp [principalAngle,pole,Complex.arg_real_mul Complex.I Real.pi_pos]
  have pos : 0≤(pole s 0).arg := Complex.arg_nonneg_iff.mpr (by simp [pole,Real.pi_pos.le])
  have lo : -(Real.pi/2)<(pole s 0).arg := by linarith [Real.pi_pos]
  have hi : (pole s 0).arg < Real.pi/2 :=
    Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (by simpa [pole] using hp))
  have h := Real.arctan_tan lo hi
  rw [Complex.tan_arg] at h
  have hrec := Real.arctan_inv_of_pos (div_pos hp Real.pi_pos)
  simpa [principalAngle,pole] using hrec.symm.trans (by simpa [pole] using h)

theorem principalP_eval (m : ℕ) (s : ℝ) :
    ((truncatedCycles (m+1) s).map Complex.ofRealHom).eval (pole s 0) = principalP m s := by
  rw [truncatedCycles,Finset.sum_range_succ']
  simp [principalP,Polynomial.map_sum,eval_finset_sum,Polynomial.map_monomial,eval_monomial,div_mul_eq_mul_div]

theorem pole_conjugate (s : ℝ) : pole s 1 = conj (pole s 0) := by simp [pole]; ring

theorem real_poly_conjugate (p : ℝ[X]) (z : ℂ) :
    (p.map Complex.ofRealHom).eval (conj z) = conj ((p.map Complex.ofRealHom).eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial n c => simp

theorem amplitude_conjugate (k : ℕ) (s : ℝ) :
    poleAmplitude k s 1 = conj (poleAmplitude k s 0) := by
  simp [poleAmplitude,pole_conjugate,real_poly_conjugate,←Complex.exp_conj]

theorem unit_principal (s : ℝ) (hs : 0≤s) :
    (‖pole s 0‖:ℂ)/pole s 0 = Complex.exp (-((principalAngle s:ℝ):ℂ)*I) := by
  let r := pole s 0
  have nz := pole_ne_zero s 0
  rw [principalAngle_arg hs,neg_mul,Complex.exp_neg]
  rw [←one_div (Complex.exp (((pole s 0).arg:ℂ)*I))]
  apply (div_eq_div_iff nz (Complex.exp_ne_zero _)).mpr
  simp [Complex.norm_mul_exp_arg_mul_I]

/-- Actual contributions of the principal conjugate poles to normalized degree n. -/
def principalContribution (n m : ℕ) (s : ℝ) : ℂ :=
  poleAmplitude (m+1) s 0*((‖pole s 0‖:ℂ)/pole s 0)^n+
    poleAmplitude (m+1) s 1*((‖pole s 0‖:ℂ)/pole s 1)^n

theorem principalContribution_cos (n m : ℕ) (s : ℝ) (hs : 0≤s) :
    principalContribution n m s =
      ((2*‖poleAmplitude (m+1) s 0‖*Real.cos (principalPhase n m s):ℝ):ℂ) := by
  let r := pole s 0
  let P := principalP m s
  let H := poleAmplitude (m+1) s 0
  let phi := principalAngle s
  let u : ℂ := (‖r‖:ℂ)/r
  have un : ‖u‖=1 := by simp [u,r,(norm_pos_iff.mpr (pole_ne_zero s 0)).ne']
  have fac : H = ((1+Real.exp (-s))/‖r‖:ℝ)*Complex.exp (-P)*u := by
    simp [H,poleAmplitude,principalP_eval,P,u,r,Complex.ofReal_div]
    field_simp [(norm_pos_iff.mpr (pole_ne_zero s 0)).ne']
  have npos : 0≤(1+Real.exp (-s))/‖r‖ := by positivity
  have normH : ‖H‖ = ((1+Real.exp (-s))/‖r‖)*Real.exp (-P.re) := by
    conv_lhs => rw [fac]
    rw [norm_mul,norm_mul,un,mul_one,Complex.norm_real,Real.norm_of_nonneg npos,Complex.norm_exp,Complex.neg_re]
  have ue : u=Complex.exp (-(phi:ℂ)*I) := unit_principal s hs
  have expid : Complex.exp (-P)*u*u^n = Complex.exp (-P-(n+1:ℂ)*phi*I) := by
    rw [ue,←Complex.exp_nat_mul,←Complex.exp_add,←Complex.exp_add]
    congr 1; ring
  have reid : (H*u^n).re = ‖H‖*Real.cos (principalPhase n m s) := by
    conv_lhs => rw [fac]
    rw [show ((1+Real.exp (-s))/‖r‖:ℝ)*Complex.exp (-P)*u*u^n =
      ((1+Real.exp (-s))/‖r‖:ℝ)*(Complex.exp (-P)*u*u^n) by ring,expid,Complex.re_ofReal_mul,normH]
    have rr : (-P-(n+1:ℂ)*phi*I).re = -P.re := by simp [Complex.mul_re,Complex.mul_im]
    have ii : (-P-(n+1:ℂ)*phi*I).im = -principalPhase n m s := by
      simp [Complex.mul_re,Complex.mul_im,principalPhase,phi,P]; ring
    rw [Complex.exp_re,rr,ii,Real.cos_neg]
    ring
  have hh : principalContribution n m s = H*u^n + conj (H*u^n) := by
    simp [principalContribution,H,u,r,amplitude_conjugate,pole_conjugate]
  rw [hh,Complex.add_conj,reid]; push_cast; ring


theorem principalContribution_difference (n m : ℕ) (s : ℝ) (hs : 0≤s) :
    principalContribution (n+1) m s -
      (Real.cos (principalAngle s):ℂ)*principalContribution n m s =
      (-2*‖poleAmplitude (m+1) s 0‖*Real.sin (principalAngle s)*
        Real.sin (principalPhase n m s):ℝ) := by
  rw [principalContribution_cos _ _ _ hs,principalContribution_cos _ _ _ hs]
  have shift : principalPhase (n+1) m s = principalPhase n m s+principalAngle s := by
    simp only [principalPhase,Nat.cast_add,Nat.cast_one]; ring
  rw [shift,Real.cos_add]
  push_cast
  ring

end LongCycle
