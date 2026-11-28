import LongCycle.EndpointVertical
import LongCycle.Generator

noncomputable section
namespace LongCycle
open Real Complex Polynomial
open scoped BigOperators

private theorem large_s_kernel {s : ℝ} {k a : ℕ} (hk : 3≤k) (ha : a+1<k) (hs : 2*(k:ℝ)≤s) :
    |cycleKernel (a+1) s| ≤ (10/9)*Real.exp (-s) := by
  let q := Real.exp (-s)
  have sp : 0<s := by
    have posk : (3:ℝ)≤k := by exact_mod_cast hk
    linarith only [posk,hs]
  have qp : 0<q := Real.exp_pos _
  have ak : (a:ℝ)+1 < k := by exact_mod_cast ha
  have k3 : (3:ℝ)≤k := by exact_mod_cast hk
  have two : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have e3 : 10 ≤ Real.exp (3:ℝ) := by
    have := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤3) 5
    norm_num [Finset.sum_range_succ,Nat.factorial] at this
    linarith only [this]
  have small : (2:ℝ)^a*q ≤ 1/10 := by
    have p := pow_le_pow_left₀ (by norm_num) two a
    rw [←Real.exp_nat_mul,mul_one] at p
    have less : (a:ℝ)-s ≤ -3 := by linarith only [ak,k3,hs]
    calc
      _ ≤ Real.exp (a:ℝ)*Real.exp (-s) := mul_le_mul_of_nonneg_right p qp.le
      _ = Real.exp ((a:ℝ)-s) := by rw [←Real.exp_add];rfl
      _ ≤ Real.exp (-(3:ℝ)) := Real.exp_le_exp.mpr less
      _ ≤ _ := by rw [Real.exp_neg,←one_div];exact one_div_le_one_div_of_le (by norm_num) e3
  let f (u : ℕ) : ℂ := (((u+1:ℕ):ℂ)^a)*(-(q:ℂ))^(u+1)
  have H : HasSum f (cycleKernel (a+1) s:ℂ) := cycleKernel_hasSum_positive_indices sp a
  have b (u : ℕ) : ‖f u‖ ≤ q*(1/10:ℝ)^u := by
    simp only [f,norm_mul,norm_pow,norm_neg,Complex.norm_real,
      Real.norm_of_nonneg qp.le,Nat.cast_add,Nat.cast_one]
    rw [show ‖(u:ℂ)+1‖=(u:ℝ)+1 by norm_cast]
    have growth : (u:ℝ)+1 ≤ (2:ℝ)^u := by
      have h := one_add_mul_le_pow (a:=(1:ℝ)) (by norm_num) u
      norm_num at h
      linarith only [h]
    rw [pow_succ q]
    have p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) growth a)
      (mul_nonneg (pow_nonneg qp.le u) qp.le)
    refine p.trans ?_
    rw [←pow_mul,Nat.mul_comm u a,pow_mul]
    have h := pow_le_pow_left₀ (mul_nonneg (by positivity) qp.le) small u
    rw [mul_pow] at h
    nlinarith only [mul_le_mul_of_nonneg_left h qp.le]
  have g := (hasSum_geometric_of_lt_one (r:=(1/10:ℝ)) (by norm_num) (by norm_num)).mul_left q
  have sum := Summable.of_nonneg_of_le (fun u => norm_nonneg (f u)) b g.summable
  have all := (norm_tsum_le_tsum_norm sum).trans (sum.tsum_le_tsum b g.summable)
  rw [H.tsum_eq,g.tsum_eq,Complex.norm_real,Real.norm_eq_abs] at all
  norm_num at all
  linarith only [all]

/-- Uniform bound for the entire truncated exponent on the outermost
candidate Cauchy circle and its disk, valid for arbitrary k≥3 and s≥2k. -/
theorem outer_disk_polynomial {k : ℕ} (hk : 3≤k) {s : ℝ} (hs : 2*(k:ℝ)≤s)
    {z : ℂ} (hz : ‖z‖ ≤ (6/5)*‖pole s 0‖) :
    ‖((truncatedCycles k s).map Complex.ofRealHom).eval z‖ ≤ 3/5 := by
  let R := ‖pole s 0‖
  have rp : 0<R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have kp : (3:ℝ)≤k := by exact_mod_cast hk
  have sp : 0<s := by linarith only [hs,kp]
  have rr : R^2=s^2+Real.pi^2 := radius_sq s
  have pi10 : Real.pi^2 ≤ 10 := ((sq_le_sq₀ Real.pi_pos.le (by norm_num)).mpr Real.pi_lt_d2.le).trans (by norm_num)
  let A := (10/9)*Real.exp (-s)*(12/5:ℝ)^(k-1)
  let t (j : ℕ) : ℂ := if j=0 then 0 else (cycleKernel j s:ℂ)*z^j/(j.factorial:ℂ)
  have P : ((truncatedCycles k s).map Complex.ofRealHom).eval z = ∑ j ∈ Finset.range k, t j := by
    simp only [truncatedCycles,Polynomial.map_sum,Polynomial.eval_finset_sum,t]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp [Polynomial.map_monomial,Polynomial.eval_monomial,div_mul_eq_mul_div]
  have bound (j : ℕ) (hj : j ∈ Finset.range k) : ‖t j‖ ≤ A*((R/2)^j/(j.factorial:ℝ)) := by
    have jk := Finset.mem_range.mp hj
    by_cases j0 : j=0
    · subst j; simp [t,A];positivity
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero j0
    have ker := large_s_kernel hk jk hs
    have base : ‖z‖ ≤ (12/5)*(R/2) := by change ‖z‖≤(6/5)*R at hz; linarith only [hz]
    have p := pow_le_pow_left₀ (norm_nonneg _) base (a+1)
    rw [mul_pow] at p
    have p' := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤12/5) (show a+1≤k-1 by omega)
    have b := mul_le_mul ker (p.trans (mul_le_mul_of_nonneg_right p' (by positivity))) (by positivity) (by positivity)
    simp only [t,if_neg j0,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,Complex.norm_natCast]
    calc
      _ ≤ _ := div_le_div_of_nonneg_right b (by positivity)
      _ = _ := by dsimp [A];ring
  have sum := (norm_sum_le (Finset.range k) t).trans (Finset.sum_le_sum bound)
  rw [←Finset.mul_sum] at sum
  have S : A*(∑ j ∈ Finset.range k, (R/2)^j/(j.factorial:ℝ)) ≤ A*Real.exp (R/2) :=
    mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) k) (by dsimp [A];positivity)
  have E : A*Real.exp (R/2) = (10/9)*(12/5:ℝ)^(k-1)*Real.exp (-(s-R/2)) := by
    dsimp [A]
    rw [show -(s-R/2) = -s+R/2 by ring,Real.exp_add];ring
  rw [P]
  refine sum.trans (S.trans (E.le.trans ?_))
  by_cases k3 : k=3
  · subst k
    have s6 : 6≤s := by norm_num at hs; exact hs
    have ub : R ≤ (7/6)*s := by
      apply (sq_le_sq₀ rp.le (by positivity)).mp
      nlinarith only [rr,pi10,(sq_le_sq₀ (by norm_num) sp.le).mpr s6]
    have e5 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤5/2) 9
    norm_num [Finset.sum_range_succ,Nat.factorial] at e5
    have e : Real.exp (-(s-R/2)) ≤ 1/12 := by
      apply (Real.exp_le_exp.mpr (by linarith only [s6,ub] : -(s-R/2) ≤ -(5/2:ℝ))).trans
      rw [Real.exp_neg,←one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith only [e5])
    norm_num at e ⊢
    linarith only [e]
  have k4 : (4:ℝ)≤k := by exact_mod_cast (by omega : 4≤k)
  have s8 : 8≤s := by linarith only [hs,k4]
  have ub : R ≤ (13/12)*s := by
    apply (sq_le_sq₀ rp.le (by positivity)).mp
    nlinarith only [rr,pi10,(sq_le_sq₀ (by norm_num) sp.le).mpr s8]
  have e11 := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤11/12) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at e11
  have c12 : (12/5:ℝ) ≤ Real.exp (11/12) := by linarith only [e11]
  have cut : (s-R/2) ≥ (k:ℝ)*(11/12) := by linarith only [hs,ub]
  have p := (pow_le_pow_left₀ (by norm_num) c12 k).trans
    (show Real.exp (11/12)^k ≤ Real.exp (s-R/2) by rw [←Real.exp_nat_mul]; exact Real.exp_le_exp.mpr cut)
  rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  have rel : (12/5:ℝ)^k = (12/5)^(k-1)*(12/5) := by
    conv_lhs => rw [show k = (k-1)+1 by omega,pow_succ]
  rw [rel] at p
  nlinarith only [p,pow_nonneg (by norm_num : (0:ℝ)≤12/5) (k-1)]

end LongCycle
