import LongCycle.EndpointVertical
import LongCycle.PrincipalResidues

noncomputable section
namespace LongCycle
open Complex Real Set
open scoped BigOperators

/-- Moving between two nonnegative heights gives a factor equal to their
difference. The bound retains the upper radius. -/
theorem truncatedGamma_vertical (m : ℕ) (x a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    ‖truncatedGamma m ((x:ℂ)+(b:ℂ)*I)-truncatedGamma m ((x:ℂ)+(a:ℂ)*I)‖ ≤
      (b-a)*(Real.exp (-x)*‖(x:ℂ)+(b:ℂ)*I‖^m/(m.factorial:ℝ)) := by
  let z (t : ℂ) := (x:ℂ)+t*I
  let R := ‖z b‖
  let C := Real.exp (-x)*R^m/(m.factorial:ℝ)
  have dh (t : ℂ) : HasDerivAt (fun v : ℂ => truncatedGamma m (z v))
      (-complexAtom m (z t)*I) t := by
    have hz : HasDerivAt z I t := by simpa [z] using ((hasDerivAt_id t).mul_const I).const_add (x:ℂ)
    exact (truncatedGamma_deriv m (z t)).comp t hz
  have bound (t : ℝ) (ht : t ∈ Ico a b) : ‖-complexAtom m (z t)*I‖ ≤ C := by
    have htR : ‖z t‖ ≤ R := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [z,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.I_im,Complex.I_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero,add_zero,zero_add,mul_one]
      nlinarith only [(sq_le_sq₀ (ha.trans ht.1) (ha.trans hab)).mpr ht.2.le]
    simp only [norm_mul,norm_neg,Complex.norm_I,mul_one,complexAtom,norm_div,
      norm_pow,Complex.norm_exp,Complex.norm_natCast,Complex.neg_re]
    have hx : (z (t:ℂ)).re = x := by simp [z,Complex.mul_re]
    rw [hx]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) htR m) (Real.exp_pos _).le) (by positivity)
  have lip := norm_image_sub_le_of_norm_deriv_le_segment' (a:=a) (b:=b)
    (fun t _ => (dh (t:ℂ)).comp_ofReal.hasDerivWithinAt) bound b (right_mem_Icc.mpr hab)
  simpa only [z,C,R,mul_comm] using lip

/-- Value of the actual truncated single-cycle exponent at any pole. -/
def cutoffAtPole (m : ℕ) (s : ℝ) (d : ℤ) : ℂ :=
  ((truncatedCycles (m+1) s).map Complex.ofRealHom).eval (pole s d)

theorem cutoffAtPole_zero (m : ℕ) (s : ℝ) : cutoffAtPole m s 0=principalP m s := principalP_eval m s

private theorem cutoffAtPole_sum (m : ℕ) (s : ℝ) (d : ℤ) :
    cutoffAtPole m s d =
    ∑ a ∈ Finset.range m, (cycleKernel (a+1) s:ℂ)*(pole s d)^(a+1)/((a+1).factorial:ℂ) := by
  rw [cutoffAtPole,truncatedCycles,Finset.sum_range_succ']
  simp [Polynomial.map_sum,Polynomial.eval_finset_sum,Polynomial.map_monomial,
    Polynomial.eval_monomial,div_mul_eq_mul_div]

private theorem exp_neg_odd_pole (s : ℝ) (d : ℤ) :
    Complex.exp (-pole s d) = -(Real.exp (-s):ℂ) := by
  have he : -pole s d = ((-(s:ℝ):ℂ) - (Real.pi:ℂ)*I) + (d:ℂ)*(2*Real.pi*I) := by
    simp [pole]; ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,Complex.exp_sub,Complex.exp_pi_mul_I]
  simp [Complex.ofReal_exp]
  ring

private def gammaPoleTerm (m : ℕ) (s : ℝ) (d : ℤ) (u : ℕ) : ℂ :=
  (truncatedGamma m ((u:ℂ)*pole s d) - (-(Real.exp (-s):ℂ))^u)/(u:ℂ)

private theorem gammaPoleTerm_sum {s : ℝ} (hs : 0<s) (m : ℕ) (d : ℤ) :
    HasSum (fun u : ℕ => gammaPoleTerm m s d (u+1)) (cutoffAtPole m s d) := by
  let q : ℂ := -(Real.exp (-s):ℂ)
  let z := pole s d
  have he (u : ℕ) : Complex.exp (-((u:ℂ)*z)) = q^u := by
    rw [←mul_neg,Complex.exp_nat_mul,exp_neg_odd_pole]
  induction m with
  | zero =>
    have h (u : ℕ) : gammaPoleTerm 0 s d u=0 := by
      simp [gammaPoleTerm,truncatedGamma,complexAtom,show Complex.exp (-((u:ℂ)*pole s d))=q^u from he u,q]
    simp only [h,cutoffAtPole_sum,Finset.range_zero,Finset.sum_empty]
    exact hasSum_zero
  | succ m ih =>
    have b := ((cycleKernel_hasSum_positive_indices hs m).mul_right (z^(m+1))).div_const
      ((m+1).factorial:ℂ)
    have hh := ih.add b
    rw [cutoffAtPole_sum,Finset.sum_range_succ,←cutoffAtPole_sum] 
    apply hh.congr_fun
    intro i
    let u := i+1
    have un : (u:ℂ) ≠ 0 := by exact_mod_cast (show u≠0 by dsimp [u]; omega)
    symm
    change gammaPoleTerm m s d u+((u:ℂ)^m*q^u*z^(m+1)/((m+1).factorial:ℂ)) =
      gammaPoleTerm (m+1) s d u
    have ht (t : ℂ) : truncatedGamma (m+1) t=truncatedGamma m t+complexAtom (m+1) t := by
      rw [truncatedGamma,Finset.sum_range_succ]; rfl
    rw [gammaPoleTerm,gammaPoleTerm,ht]
    change ( (truncatedGamma m ((u:ℂ)*z) -q^u)/(u:ℂ) + _) =
      ((truncatedGamma m ((u:ℂ)*z)+complexAtom (m+1) ((u:ℂ)*z)-q^u)/(u:ℂ))
    rw [complexAtom,he,mul_pow,pow_succ (a:=(u:ℂ))]
    field_simp [un,Nat.factorial_ne_zero]
    ring

theorem positive_pole_form (s : ℝ) (i : ℕ) :
    pole s (-(i:ℤ)) = (s:ℂ)+(((2*(i:ℝ)+1)*Real.pi:ℝ):ℂ)*I := by
  simp [pole]; ring

/-- Difference at the (2i+1)-st positive pole, with the actual root of
the denominator and the actual cutoff polynomial. -/
theorem pole_cutoff_vertical_bound (m : ℕ) (hm : 1≤m) {s : ℝ} (hs : 0<s) (i : ℕ) :
    ‖cutoffAtPole m s (-(i:ℤ))-principalP m s‖ ≤
      (2*(i:ℝ)*Real.pi)*(‖pole s (-(i:ℤ))‖/s)^m*(1/s+(2/5)/Real.sqrt m) := by
  let r := 2*(i:ℝ)+1
  let z := pole s (-(i:ℤ))
  let A := (2*(i:ℝ)*Real.pi)*(‖z‖/s)^m
  have hA : 0≤A := by dsimp [A]; positivity
  have rel (u : ℕ) :
      ‖gammaPoleTerm m s (-(i:ℤ)) (u+1)-gammaPoleTerm m s 0 (u+1)‖ ≤
        A*gammaAtom m (s*(u+1)) := by
    let v := u+1
    have vp : (0:ℝ)<v := by dsimp [v]; positivity
    have hU : ((u:ℝ)+1)=(v:ℝ) := by simp [v]
    rw [hU]
    have h1 : ((s*(v:ℝ):ℝ):ℂ) + ((Real.pi*v:ℝ):ℂ)*I = (v:ℂ)*pole s 0 := by simp [pole]; ring
    have h2 : ((s*(v:ℝ):ℝ):ℂ) + ((r*Real.pi*v:ℝ):ℂ)*I = (v:ℂ)*z := by
      simp [r,z,pole]; ring
    have hb : Real.pi*v ≤ r*Real.pi*v := by
      dsimp [r]
      nlinarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg i) Real.pi_pos.le) vp.le]
    have hv := truncatedGamma_vertical m (s*v) (Real.pi*v) (r*Real.pi*v)
      (mul_nonneg Real.pi_pos.le vp.le) hb
    rw [h1,h2,norm_mul,Complex.norm_natCast] at hv
    change ‖gammaPoleTerm m s (-(i:ℤ)) v-gammaPoleTerm m s 0 v‖ ≤ _
    unfold gammaPoleTerm
    rw [←sub_div,sub_sub_sub_cancel_right,norm_div,Complex.norm_natCast,div_le_iff₀ vp]
    refine hv.trans_eq ?_
    dsimp [A,gammaAtom,r,z]
    rw [div_pow,mul_pow,mul_pow]
    field_simp [hs.ne',Nat.factorial_ne_zero]
    ring
  obtain ⟨summ,grid⟩ := gamma_mesh_bound hm hs
  have s1 := (summable_nat_add_iff (f:=fun i : ℕ => gammaAtom m (s*i)) 1).mpr summ
  have ss : Summable (fun u : ℕ => A*gammaAtom m (s*(u+1))) := by
    simpa only [Nat.cast_add,Nat.cast_one] using s1.mul_left A
  have shifted : (∑' u : ℕ, gammaAtom m (s*(u+1))) = ∑' u : ℕ, gammaAtom m (s*u) := by
    simpa [gammaAtom,zero_pow (by omega : m≠0)] using summ.sum_add_tsum_nat_add 1
  let f (u : ℕ) := gammaPoleTerm m s (-(i:ℤ)) (u+1)-gammaPoleTerm m s 0 (u+1)
  have hh : HasSum f (cutoffAtPole m s (-(i:ℤ))-principalP m s) := by
    simpa [f,cutoffAtPole_zero] using (gammaPoleTerm_sum hs m (-(i:ℤ))).sub (gammaPoleTerm_sum hs m 0)
  have dom : Summable (fun u => ‖f u‖) := Summable.of_nonneg_of_le (fun u => norm_nonneg _) rel ss
  rw [←hh.tsum_eq]
  calc
    _ ≤ ∑' u, ‖f u‖ := norm_tsum_le_tsum_norm dom
    _ ≤ ∑' u : ℕ, A*gammaAtom m (s*(u+1)) := dom.tsum_le_tsum rel ss
    _ = A*(∑' u : ℕ, gammaAtom m (s*u)) := by rw [tsum_mul_left,shifted]
    _ ≤ _ := mul_le_mul_of_nonneg_left (grid.trans (add_le_add_left (gamma_peak_bound hm) _)) hA

end LongCycle
