import LongCycle.PoleExpansion
import LongCycle.Coordinate
import LongCycle.SingleRoots
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

noncomputable section
namespace LongCycle
open Complex Real Polynomial
open scoped BigOperators

def cycleKernel (j : ℕ) (s : ℝ) : ℝ :=
  if j=1 then negativeCoordinate s/(1-negativeCoordinate s) else scaledValue j j s

theorem coordinate_deriv (s : ℝ) : HasDerivAt negativeCoordinate (-negativeCoordinate s) s := by
  simpa [negativeCoordinate] using (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).neg)

theorem cycleKernel_deriv {j : ℕ} (hj : 0<j) (s : ℝ) :
    HasDerivAt (cycleKernel j) (-cycleKernel (j+1) s) s := by
  let t := negativeCoordinate s
  have hn : t<0 := neg_neg_of_pos (Real.exp_pos _)
  have hd : 1-t≠0 := by linarith
  have htd := coordinate_deriv s
  have hden := (hasDerivAt_const s (1:ℝ)).sub htd
  by_cases one : j=1
  · subst j
    have h := htd.div hden hd
    convert h using 1
    change -((realE 2 2).eval t/(1-t)^2)=_
    rw [show realE 2 2=X by simp [realE,Series.two_poly],eval_X]
    change -(t/(1-t)^2)=((-t)*(1-t)-t*(0-(-t)))/(1-t)^2
    ring
  have hi : 2≤j := by omega
  let p := realE j j
  have hdj := ((p.hasDerivAt t).comp s htd).div (hden.fun_pow j) (pow_ne_zero _ hd)
  convert hdj using 1
  · ext x; simp [cycleKernel,one,scaledValue,negativeCoordinate,p]
  · rw [cycleKernel,if_neg (by omega : j+1≠1)]
    change -((realE (j+1) (j+1)).eval t/(1-t)^(j+1)) =
        (p.derivative.eval t * (-t) * (1-t)^j - p.eval t * ((j:ℝ)*(1-t)^(j-1)*(0-(-t))))/((1-t)^j)^2
    rw [real_single_rec _ hi]
    change -((j*t*p.eval t+t*(1-t)*p.derivative.eval t)/(1-t)^(j+1))=_
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.cast_succ,pow_succ]
    field_simp [hd]
    ring

/-- P evaluated at the principal pole, with m terms (the cutoff k is m+1). -/
def principalP (m : ℕ) (s : ℝ) : ℂ :=
  ∑ a ∈ Finset.range m, (cycleKernel (a+1) s:ℂ)*(pole s 0)^(a+1)/((a+1).factorial:ℂ)

theorem pole_deriv (s : ℝ) : HasDerivAt (fun y : ℝ => pole y 0) (1:ℂ) s := by
  simpa [pole] using (Complex.ofRealCLM.hasDerivAt (x:=s)).add_const ((Real.pi:ℂ)*I)

theorem principalP_deriv (m : ℕ) (s : ℝ) :
    HasDerivAt (principalP m)
      ((cycleKernel 1 s:ℂ)-(cycleKernel (m+1) s:ℂ)*(pole s 0)^m/(m.factorial:ℂ)) s := by
  induction m with
  | zero => simpa [principalP] using (hasDerivAt_const s (0:ℂ))
  | succ m ih =>
    have hc := (cycleKernel_deriv (j:=m+1) (by omega) s).ofReal_comp
    have term := (hc.mul ((pole_deriv s).fun_pow (m+1))).div_const ((m+1).factorial:ℂ)
    convert ih.add term using 1
    · ext y; simp [principalP,Finset.sum_range_succ]
    · simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
        Nat.add_sub_cancel,ofReal_neg,mul_one]
      field_simp [show (m:ℂ)+1≠0 by exact_mod_cast (Nat.succ_ne_zero m),Nat.factorial_ne_zero]
      ring

/-- A smooth choice of the principal angle on the whole s-axis. -/
def principalAngle (s : ℝ) := Real.pi/2-Real.arctan (s/Real.pi)

theorem principalAngle_deriv (s : ℝ) :
    HasDerivAt principalAngle (-Real.pi/(s^2+Real.pi^2)) s := by
  have h := (hasDerivAt_const s (Real.pi/2)).sub
    ((Real.hasDerivAt_arctan _).comp s ((hasDerivAt_id s).div_const Real.pi))
  convert h using 1
  change -Real.pi/(s^2+Real.pi^2) = 0 - (1/(1+(s/Real.pi)^2))*(1/Real.pi)
  field_simp [Real.pi_ne_zero]
  ring


def principalPhase (n m : ℕ) (s : ℝ) :=
  ((n:ℝ)+1)*principalAngle s+(principalP m s).im

theorem radius_sq (s : ℝ) : ‖pole s 0‖^2=s^2+Real.pi^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [pole,pow_two]

theorem principalPhase_deriv (n m : ℕ) (s : ℝ) :
    HasDerivAt (principalPhase n m)
      (-((n:ℝ)+1)*Real.pi/‖pole s 0‖^2 -
        cycleKernel (m+1) s * ((pole s 0)^m).im/(m.factorial:ℝ)) s := by
  have hi := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (principalP_deriv m s)
  convert ((principalAngle_deriv s).const_mul ((n:ℝ)+1)).add hi using 1
  simp [radius_sq,Complex.mul_im,Complex.imCLM_apply]
  ring

/-- Imaginary-part estimate in the phase derivative, also when the power is one. -/
theorem im_pow_bound (z : ℂ) (m : ℕ) :
    |(z^(m+1)).im| ≤ ((m:ℝ)+1)*|z.im| * ‖z‖^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (n:=m+1),Complex.mul_im]
    calc
      _ ≤ |(z^(m+1)).re*z.im|+|(z^(m+1)).im*z.re| := abs_add_le _ _
      _ ≤ (‖z‖^(m+1))*|z.im|+(((m:ℝ)+1)*|z.im| * ‖z‖^m)*‖z‖ := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (by simpa using Complex.abs_re_le_norm (z^(m+1))) (abs_nonneg _))
          (mul_le_mul ih (Complex.abs_re_le_norm z) (abs_nonneg _) (by positivity))
      _ = _ := by push_cast; ring

def poleWeightSum (s : ℝ) (k : ℕ) :=
  ∑' d : ℤ, ‖(‖pole s 0‖:ℂ)/pole s d‖^k

theorem scaled_kernel_bound (s : ℝ) (hs : 0≤s) (m : ℕ) (hm : 1≤m) :
    |cycleKernel (m+1) s| * ‖pole s 0‖^(m+1)/(m.factorial:ℝ) ≤ poleWeightSum s (m+1) := by
  let r := ‖pole s 0‖
  have summ : Summable (fun d : ℤ => ‖(1:ℂ)/(pole s d)^(m+1)‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun d => pole_term_bound s _ d) (poleMajorant_summable _ (by omega))
  have h := congrArg (fun w : ℂ => ‖w‖) (single_poles hs m hm)
  simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_natCast] at h
  have hh := norm_tsum_le_tsum_norm summ
  have fk : (0:ℝ)<m.factorial := by positivity
  rw [cycleKernel,if_neg (by omega : m+1≠1),h]
  have term (d : ℤ) : ‖(r:ℂ)/pole s d‖^(m+1) = r^(m+1)*‖(1:ℂ)/(pole s d)^(m+1)‖ := by
    simp [r,div_eq_mul_inv,mul_pow]
  change _ ≤ ∑' d : ℤ, ‖(r:ℂ)/pole s d‖^(m+1)
  simp_rw [term]
  rw [tsum_mul_left]
  calc
    _ = r^(m+1)*‖∑' d : ℤ, 1/(pole s d)^(m+1)‖ := by dsimp [r]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (pow_nonneg (norm_nonneg _) _)


/-- The paper's dimensionless estimate implies strict decrease at the specific point. -/
theorem principalPhase_deriv_neg {s : ℝ} (hs : 0≤s) (n m : ℕ) (hm : 1≤m)
    (bound : min (m:ℝ) (‖pole s 0‖/Real.pi) * poleWeightSum s (m+1) < n) :
    deriv (principalPhase n m) s < 0 := by
  let r := ‖pole s 0‖
  let c := cycleKernel (m+1) s
  let v := ((pole s 0)^m).im
  let A := |c| * r^(m+1)/(m.factorial:ℝ)
  let W := poleWeightSum s (m+1)
  have rp : 0<r := norm_pos_iff.mpr (pole_ne_zero s 0)
  have cp := abs_nonneg c
  have fp : (0:ℝ)<m.factorial := by positivity
  have aw : A≤W := scaled_kernel_bound s hs m hm
  have err : |c*v/(m.factorial:ℝ)| * r^2 < (n:ℝ)*Real.pi := by
    rw [abs_div,abs_mul,abs_of_pos fp]
    by_cases cmp : (m:ℝ)≤r/Real.pi
    · change min (m:ℝ) (r/Real.pi)*W < (n:ℝ) at bound
      rw [min_eq_left cmp] at bound
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
      have vp : |v| ≤ ((i:ℝ)+1)*Real.pi*r^i := by simpa [v,r,pole,abs_of_pos Real.pi_pos] using im_pow_bound (pole s 0) i
      calc
        _ ≤ (|c| * (((i:ℝ)+1)*Real.pi*r^i)/(i+1).factorial)*r^2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left vp cp) fp.le) (sq_nonneg _)
        _ = A*(((i+1:ℕ):ℝ)*Real.pi) := by dsimp [A]; push_cast; ring
        _ ≤ W*(((i+1:ℕ):ℝ)*Real.pi) := mul_le_mul_of_nonneg_right aw (by positivity)
        _ < _ := by nlinarith only [mul_lt_mul_of_pos_right bound Real.pi_pos]
    · change min (m:ℝ) (r/Real.pi)*W < (n:ℝ) at bound
      rw [min_eq_right (le_of_not_ge cmp)] at bound
      have vp : |v|≤r^m := by simpa [v,r] using Complex.abs_im_le_norm ((pole s 0)^m)
      calc
        _ ≤ (|c| * r^m/(m.factorial:ℝ))*r^2 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left vp cp) fp.le) (sq_nonneg _)
        _ = A*r := by dsimp [A]; ring
        _ ≤ W*r := mul_le_mul_of_nonneg_right aw rp.le
        _ = ((r/Real.pi)*W)*Real.pi := by field_simp
        _ < _ := mul_lt_mul_of_pos_right bound Real.pi_pos
  rw [(principalPhase_deriv n m s).deriv]
  change -((n:ℝ)+1)*Real.pi/r^2-c*v/(m.factorial:ℝ)<0
  have h := (lt_div_iff₀ (sq_pos_of_pos rp)).mpr err
  have hneg := neg_abs_le (c*v/(m.factorial:ℝ))
  have extra := div_pos Real.pi_pos (sq_pos_of_pos rp)
  rw [show -((n:ℝ)+1)*Real.pi/r^2 = -((n:ℝ)*Real.pi/r^2)-Real.pi/r^2 by ring]
  linarith only [extra,h,hneg]

theorem phase_term_zero {j : ℕ} (hj : 2≤j) :
    ((cycleKernel j 0:ℂ)*(pole 0 0)^j/(j.factorial:ℂ)).im = 0 := by
  rcases Nat.even_or_odd j with ⟨a,ha⟩ | ho
  · have pow2 : (pole 0 0)^2=((-Real.pi^2:ℝ):ℂ) := by simp [pole,mul_pow,Complex.I_sq]
    rw [show j=2*a by omega,pow_mul,pow2]
    norm_cast
  · have h := scaled_reflection j j hj 0
    rw [neg_zero,ho.neg_one_pow,neg_one_mul] at h
    have z : cycleKernel j 0 = 0 := by rw [cycleKernel,if_neg (by omega)]; linarith
    simp [z]

theorem principalP_zero_im (m : ℕ) (hm : 1≤m) : (principalP m 0).im = -Real.pi/2 := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp [principalP,pole,cycleKernel,negativeCoordinate,Complex.mul_im]
    norm_num [Complex.div_re,Complex.normSq_apply]
    ring
  | succ m hm ih =>
    rw [principalP,Finset.sum_range_succ,Complex.add_im,phase_term_zero (by omega),add_zero]
    exact ih

theorem principalPhase_zero (n m : ℕ) (hm : 1≤m) :
    principalPhase n m 0 = (n:ℝ)*Real.pi/2 := by
  simp [principalPhase,principalAngle,principalP_zero_im _ hm]; ring

end LongCycle
