import LongCycle.RetainedPairErrors
import LongCycle.AllCircle

noncomputable section
namespace LongCycle
open Real Complex
open scoped BigOperators

theorem disk_residue_power {m i n : ℕ} {s M : ℝ}
    (disk : ∀ z : ℂ, ‖z‖≤(6/5)*‖pole s 0‖ → ‖((truncatedCycles (m+1) s).map Complex.ofRealHom).eval z‖≤M)
    (inside : ‖pole s (-(i:ℤ))‖≤(6/5)*‖pole s 0‖) :
    (‖poleAmplitude (m+1) s (-(i:ℤ))‖/‖poleAmplitude (m+1) s 0‖)*
      (‖pole s 0‖/‖pole s (-(i:ℤ))‖)^n ≤
       Real.exp (2*M)*(‖pole s 0‖/‖pole s (-(i:ℤ))‖)^(n+1) := by
  let v := ‖pole s 0‖/‖pole s (-(i:ℤ))‖
  have v0 : 0≤v := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have p := disk _ inside
  have p' := disk (pole s 0) (by linarith only [norm_nonneg (pole s 0)])
  change ‖cutoffAtPole m s (-(i:ℤ))‖≤M at p
  rw [principalP_eval] at p'
  have h := norm_sub_le (cutoffAtPole m s (-(i:ℤ))) (principalP m s)
  have q := (poleAmplitude_ratio_bound m s (-(i:ℤ))).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [p,p',h] : _≤2*M)) v0)
  exact (mul_le_mul_of_nonneg_right q (pow_nonneg v0 n)).trans_eq (by dsimp [v]; rw [pow_succ]; ring)

theorem positive_pole_radius_difference (s : ℝ) (i : ℕ) :
    ‖pole s (-(i:ℤ))‖^2=‖pole s 0‖^2+(((2*(i:ℝ)+1)^2-1)*Real.pi^2) := by
  rw [pole_norm_sq,radius_sq]; push_cast; ring

theorem interior_gaussian_decay {n i : ℕ} {s : ℝ} (hs : 0≤s) (hsn : s≤3*Real.sqrt n)
    (inside : ‖pole s (-(i:ℤ))‖≤(6/5)*‖pole s 0‖) :
    (‖pole s 0‖/‖pole s (-(i:ℤ))‖)^(n+1) ≤ Real.exp (-(2/5)*((2*(i:ℝ)+1)^2-1)) := by
  let R := ‖pole s 0‖
  let U := ‖pole s (-(i:ℤ))‖
  let r := 2*(i:ℝ)+1
  let D := (r^2-1)*Real.pi^2
  let x := D/R^2
  let v := R/U
  have rp : 0<R := norm_pos_iff.mpr (pole_ne_zero _ _)
  have up : 0<U := norm_pos_iff.mpr (pole_ne_zero _ _)
  have vp : 0<v := div_pos rp up
  have fr : 0≤r^2-1 := by dsimp [r];nlinarith only [sq_nonneg (i:ℝ),Nat.cast_nonneg (α:=ℝ) i]
  have d0 : 0≤D := mul_nonneg fr (sq_nonneg _)
  have x0 : 0≤x := div_nonneg d0 (sq_nonneg _)
  have d : U^2=R^2+D := positive_pole_radius_difference s i
  have xR : x*R^2=D := div_mul_cancel₀ _ (pow_ne_zero _ rp.ne')
  have xsmall : x≤11/25 := by
    have h := (sq_le_sq₀ up.le (by positivity : 0≤6/5*R)).mpr inside
    rw [mul_pow,d] at h
    apply (div_le_iff₀ (sq_pos_of_pos rp)).mpr
    linarith only [h]
  have unit : (1+x)*v^2=1 := by
    dsimp [v,x]; rw [div_pow]; field_simp [up.ne',rp.ne']; nlinarith only [d]
  have logeq := congrArg Real.log unit
  rw [Real.log_mul (by linarith : 1+x≠0) (pow_ne_zero _ vp.ne'),Real.log_pow,Real.log_one] at logeq
  have eqc : Real.log (1+x) = -2*Real.log v := by norm_num at logeq; linarith only [logeq]
  have lower : (4/5)*x ≤ Real.log (1+x) := by
    apply le_trans _ (Real.le_log_one_add_of_nonneg x0)
    apply (le_div_iff₀ (by linarith : 0<x+2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right xsmall x0,x0]
  have np : (0:ℝ)≤(n:ℝ)+1 := by positivity
  have pc : (9:ℝ)≤Real.pi^2 := by nlinarith only [(sq_le_sq₀ (by norm_num) Real.pi_pos.le).mpr Real.pi_gt_three.le]
  have rc : R^2 ≤ ((n:ℝ)+1)*Real.pi^2 := by
    have h := (sq_le_sq₀ hs (by positivity : 0≤3*Real.sqrt n)).mpr hsn
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at h
    change ‖pole s 0‖^2≤_; rw [radius_sq]
    nlinarith only [h,mul_le_mul_of_nonneg_left pc (Nat.cast_nonneg n)]
  have gain : r^2-1 ≤ ((n:ℝ)+1)*x := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos rp)).mp
    calc
      _ ≤ (r^2-1)*(((n:ℝ)+1)*Real.pi^2) := mul_le_mul_of_nonneg_left rc fr
      _ = ((n:ℝ)+1)*(x*R^2) := by rw [xR]; dsimp [D];ring
      _ = _ := by ring
  have ln := mul_le_mul_of_nonneg_left lower np
  rw [eqc] at ln
  change v^(n+1) ≤ Real.exp (-(2/5)*(r^2-1))
  rw [←Real.exp_log vp,←Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_add,Nat.cast_one]
  linarith only [gain,ln]

/-- Geometric majorant used for all secondary poles inside 6R/5. -/
def contourPoleMajorant (i : ℕ) := (3*Real.exp (-2))*(1/100:ℝ)^i

theorem contourPoleMajorant_sum :
    Summable contourPoleMajorant ∧ (∑' i : ℕ, contourPoleMajorant i) ≤ 21/50 := by
  have g := (hasSum_geometric_of_lt_one (r:=(1/100:ℝ)) (by norm_num) (by norm_num)).mul_left (3*Real.exp (-2))
  refine ⟨g.summable,?_⟩
  change (∑' i : ℕ, (3*Real.exp (-2))*(1/100:ℝ)^i) ≤ _
  rw [g.tsum_eq,Real.exp_neg]
  have e := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  have e2 := pow_le_pow_left₀ (by norm_num : 0≤(27:ℝ)/10) (show (27:ℝ)/10≤Real.exp 1 by linarith only [e]) 2
  rw [←Real.exp_nat_mul] at e2; norm_num at e2
  field_simp
  linarith only [e2]

theorem disk_secondary_majorant {m n : ℕ} {s : ℝ} (hs : 0≤s) (hsn : s≤3*Real.sqrt n)
    (disk : ∀ z : ℂ, ‖z‖≤(6/5)*‖pole s 0‖ → ‖((truncatedCycles (m+1) s).map Complex.ofRealHom).eval z‖≤3/5)
    (i : ℕ) (inside : ‖pole s (-((i+1:ℕ):ℤ))‖≤(6/5)*‖pole s 0‖) :
    (2*(i:ℝ)+3)*(‖poleAmplitude (m+1) s (-((i+1:ℕ):ℤ))‖/‖poleAmplitude (m+1) s 0‖)*
      (‖pole s 0‖/‖pole s (-((i+1:ℕ):ℤ))‖)^n ≤ contourPoleMajorant i := by
  have h := (disk_residue_power (n:=n) disk inside).trans (mul_le_mul_of_nonneg_left
    (interior_gaussian_decay hs hsn inside) (Real.exp_pos _).le)
  rw [←Real.exp_add] at h
  push_cast at h
  have ii : (i:ℝ)≤(i:ℝ)^2 := by
    by_cases z : i=0
    · simp [z]
    · have o : (1:ℝ)≤ i := by exact_mod_cast (by omega : 1 ≤ i)
      nlinarith only [mul_nonneg (Nat.cast_nonneg i) (sub_nonneg.mpr o)]
  have q := h.trans (Real.exp_le_exp.mpr (by nlinarith only [ii] :
    2*((3:ℝ)/5)+-(2/5)*((2*((i:ℝ)+1)+1)^2-1) ≤ -2+(i:ℝ)*(-6)))
  have fi : 2*(i:ℝ)+3 ≤ 3*(5/3:ℝ)^i := by
    have t := one_add_mul_le_pow (a:=(2/3:ℝ)) (by norm_num) i
    norm_num at t; linarith only [t]
  have e6 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤6) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at e6
  have step : (5/3)*Real.exp (-6) ≤ 1/100 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [e6]
  rw [mul_assoc]
  calc
    _ ≤ _ := mul_le_mul fi q (by positivity) (by positivity)
    _ = (3*Real.exp (-2))*((5/3)*Real.exp (-6))^i := by rw [Real.exp_add,Real.exp_nat_mul,mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) step i) (by positivity)

end LongCycle
