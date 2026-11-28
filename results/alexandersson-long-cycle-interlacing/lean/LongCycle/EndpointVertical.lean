import LongCycle.CutoffGamma

noncomputable section
namespace LongCycle
open Complex Real Set
open scoped BigOperators

def complexAtom (m : ℕ) (z : ℂ) := Complex.exp (-z)*z^m/(m.factorial:ℂ)

def truncatedGamma (m : ℕ) (z : ℂ) := ∑ j ∈ Finset.range (m+1), complexAtom j z

theorem truncatedGamma_real (m : ℕ) (x : ℝ) :
    truncatedGamma m (x:ℂ) = (gammaTail m x:ℂ) := by
  simp [truncatedGamma,complexAtom,gammaTail,gammaAtom,Complex.ofReal_exp]

theorem truncatedGamma_deriv (m : ℕ) (z : ℂ) :
    HasDerivAt (truncatedGamma m) (-complexAtom m z) z := by
  induction m with
  | zero =>
    convert (hasDerivAt_id z).neg.cexp using 1
    · ext t; simp [truncatedGamma,complexAtom]
    · simp [complexAtom]
  | succ m ih =>
    have h := (((hasDerivAt_id z).neg.cexp.mul ((hasDerivAt_id z).fun_pow (m+1))).div_const
      ((m+1).factorial:ℂ))
    convert ih.add h using 1
    · ext t
      rw [truncatedGamma,Finset.sum_range_succ]
      rfl
    · change -(Complex.exp (-z)*z^(m+1)/_) = -complexAtom m z + _
      unfold complexAtom
      simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Pi.neg_apply,
        id_eq,Nat.add_sub_cancel, mul_one]
      rw [pow_succ]
      field_simp [Nat.factorial_ne_zero,show (m:ℂ)+1≠0 by exact_mod_cast Nat.succ_ne_zero m]
      ring

/-- Bound the imaginary part of the truncated exponential by moving up a
vertical segment.  Its complex derivative leaves only the top term. -/
theorem truncatedGamma_im_bound (m : ℕ) (x b : ℝ) (hb : 0 ≤ b) :
    |(truncatedGamma m ((x:ℂ)+(b:ℂ)*I)).im| ≤
      b*(Real.exp (-x)*‖(x:ℂ)+(b:ℂ)*I‖^m/(m.factorial:ℝ)) := by
  let z (t : ℂ) := (x:ℂ)+t*I
  let R := ‖z b‖
  let C := Real.exp (-x)*R^m/(m.factorial:ℝ)
  have dh (t : ℂ) : HasDerivAt (fun v : ℂ => truncatedGamma m (z v))
      (-complexAtom m (z t)*I) t := by
    have hz : HasDerivAt z I t := by simpa [z] using ((hasDerivAt_id t).mul_const I).const_add (x:ℂ)
    exact (truncatedGamma_deriv m (z t)).comp t hz
  have bound (t : ℝ) (ht : t ∈ Ico 0 b) : ‖-complexAtom m (z t)*I‖ ≤ C := by
    have htR : ‖z t‖ ≤ R := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [z,Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,
        Complex.mul_re,Complex.mul_im,Complex.I_im,Complex.I_re,Complex.ofReal_re,
        Complex.ofReal_im,mul_zero,sub_zero,add_zero,zero_add,mul_one]
      nlinarith only [(sq_le_sq₀ ht.1 hb).mpr ht.2.le]
    simp only [norm_mul,norm_neg,Complex.norm_I,mul_one,complexAtom,norm_div,
      norm_pow,Complex.norm_exp,Complex.norm_natCast,Complex.neg_re]
    have hx : (z (t:ℂ)).re = x := by simp [z,Complex.mul_re]
    rw [hx]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) htR m) (Real.exp_pos _).le) (by positivity)
  have lip := norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=b)
    (fun t _ => (dh (t:ℂ)).comp_ofReal.hasDerivWithinAt) bound b (right_mem_Icc.mpr hb)
  have hi := (Complex.abs_im_le_norm _).trans lip
  simpa [z,C,R,Complex.sub_im,truncatedGamma_real,mul_comm] using hi

private def endpointBase (s : ℝ) : ℂ := -(Real.exp (-s):ℂ)

private theorem endpointBase_exp (s : ℝ) :
    Complex.exp (-pole s 0) = endpointBase s := by
  have he : -pole s 0 = (-(s:ℝ):ℂ) - (Real.pi:ℂ)*I := by simp [pole]; ring
  rw [he,Complex.exp_sub,Complex.exp_pi_mul_I]
  simp [endpointBase,Complex.ofReal_exp]
  ring

private theorem endpointKernelSum {s : ℝ} (hs : 0<s) (a : ℕ) :
    HasSum (fun u : ℕ => (((u+1:ℕ):ℂ)^a)*(endpointBase s)^(u+1))
      (cycleKernel (a+1) s:ℂ) := by
  cases a with
  | zero =>
    have hnorm : ‖endpointBase s‖ < 1 := by
      rw [endpointBase,norm_neg,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.exp_lt_one_iff]; linarith
    have h := (hasSum_geometric_of_norm_lt_one hnorm).mul_right (endpointBase s)
    simpa [cycleKernel,negativeCoordinate,endpointBase,pow_succ,div_eq_mul_inv,mul_comm] using h
  | succ a =>
    apply (hasSum_nat_add_iff (f:=fun u : ℕ => (u:ℂ)^(a+1)*(endpointBase s)^u) 1).2
    simpa [cycleKernel,endpointBase] using single_fourier hs (a+1) (by omega)

private def endpointTerm (m : ℕ) (s : ℝ) (u : ℕ) : ℂ :=
  ∑ a ∈ Finset.range m, (u:ℂ)^a*(endpointBase s)^u*(pole s 0)^(a+1)/((a+1).factorial:ℂ)

private theorem endpointTerm_hasSum {s : ℝ} (hs : 0<s) (m : ℕ) :
    HasSum (fun i : ℕ => endpointTerm m s (i+1)) (principalP m s) := by
  induction m with
  | zero => simpa [endpointTerm,principalP] using (hasSum_zero (β:=ℕ) (α:=ℂ))
  | succ m ih =>
    have term := ((endpointKernelSum hs m).mul_right ((pole s 0)^(m+1))).div_const
      ((m+1).factorial:ℂ)
    simpa only [endpointTerm,principalP,Finset.sum_range_succ] using ih.add term

private theorem endpointTerm_identity (m u : ℕ) (s : ℝ) :
    (u:ℂ)*endpointTerm m s u =
      truncatedGamma m ((u:ℂ)*pole s 0) - (endpointBase s)^u := by
  have he : Complex.exp (-((u:ℂ)*pole s 0)) = (endpointBase s)^u := by
    rw [←mul_neg,Complex.exp_nat_mul,endpointBase_exp]
  induction m with
  | zero => simp [endpointTerm,truncatedGamma,complexAtom,he]
  | succ m ih =>
    rw [endpointTerm,Finset.sum_range_succ,mul_add,truncatedGamma,Finset.sum_range_succ]
    change (u:ℂ)*endpointTerm m s u+_ = truncatedGamma m ((u:ℂ)*pole s 0)+_-_
    rw [ih,complexAtom,he,mul_pow,pow_succ (n:=m) (a:=(u:ℂ))]
    ring

private theorem endpointTerm_im_bound (m i : ℕ) {s : ℝ} (hs : 0<s) :
    |(endpointTerm m s (i+1)).im| ≤
      (Real.pi*(‖pole s 0‖/s)^m)*gammaAtom m (s*(i+1)) := by
  let u := i+1
  have hu : (0:ℝ)<u := by dsimp [u]; positivity
  have hcast : ((u:ℂ)*pole s 0) = ((s*(u:ℝ):ℝ):ℂ)+((Real.pi*(u:ℝ):ℝ):ℂ)*I := by
    simp [pole]; ring
  have hi := congrArg Complex.im (endpointTerm_identity m u s)
  have hb : ((endpointBase s)^u).im = 0 := by
    rw [show endpointBase s = ((-Real.exp (-s):ℝ):ℂ) by simp [endpointBase],←Complex.ofReal_pow]
    rfl
  simp only [Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero,
    Complex.sub_im,hb,sub_zero] at hi
  have hv := truncatedGamma_im_bound m (s*u) (Real.pi*u) (mul_nonneg Real.pi_pos.le hu.le)
  rw [←hcast,norm_mul,Complex.norm_natCast] at hv
  rw [←hi,abs_mul,abs_of_pos hu] at hv
  rw [←Nat.cast_one (R:=ℝ),←Nat.cast_add (R:=ℝ)]
  change |(endpointTerm m s u).im| ≤ (Real.pi*(‖pole s 0‖/s)^m)*gammaAtom m (s*u)
  apply (mul_le_mul_iff_right₀ hu).mp
  calc
    _ ≤ _ := hv
    _ = _ := by
      unfold gammaAtom
      rw [div_pow,mul_pow,mul_pow]
      field_simp [hs.ne',Nat.factorial_ne_zero]

/-- The actual truncated single-cycle exponent, including the Fourier-to-mesh
identification and the sharp single-peak lattice correction. -/
theorem principalP_vertical_bound (m : ℕ) (hm : 1 ≤ m) {s : ℝ} (hs : 0<s) :
    |(principalP m s).im| ≤
      Real.pi*(‖pole s 0‖/s)^m*(1/s+(2/5)/Real.sqrt m) := by
  let A := Real.pi*(‖pole s 0‖/s)^m
  have hA : 0≤A := by dsimp [A]; positivity
  have ⟨summ,grid⟩ := gamma_mesh_bound hm hs
  have s1 := (summable_nat_add_iff (f:=fun i : ℕ => gammaAtom m (s*i)) 1).mpr summ
  have ss : Summable (fun i : ℕ => A*gammaAtom m (s*(i+1))) := by
    simpa only [Nat.cast_add,Nat.cast_one] using s1.mul_left A
  have sh := summ.sum_add_tsum_nat_add 1
  have shifted : (∑' i : ℕ, gammaAtom m (s*(i+1))) = ∑' i : ℕ, gammaAtom m (s*i) := by
    simpa [gammaAtom,zero_pow (by omega : m≠0)] using sh
  have h := Complex.hasSum_im (endpointTerm_hasSum hs m)
  have dom := Summable.of_nonneg_of_le (fun i : ℕ => abs_nonneg (endpointTerm m s (i+1)).im)
    (fun i => endpointTerm_im_bound m i hs) ss
  rw [←h.tsum_eq]
  calc
    _ ≤ ∑' i : ℕ, |(endpointTerm m s (i+1)).im| := by
      simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
        (f:=fun i : ℕ => (endpointTerm m s (i+1)).im) (by simpa only [Real.norm_eq_abs] using dom)
    _ ≤ ∑' i : ℕ, A*gammaAtom m (s*(i+1)) := dom.tsum_le_tsum (fun i => endpointTerm_im_bound m i hs) ss
    _ = A*(∑' i : ℕ, gammaAtom m (s*i)) := by rw [tsum_mul_left,shifted]
    _ ≤ _ := mul_le_mul_of_nonneg_left (grid.trans (add_le_add_left (gamma_peak_bound hm) _)) hA

/-- Positive Fourier indices contribute the geometric term at j=1 as well. -/
theorem cycleKernel_hasSum_positive_indices {s : ℝ} (hs : 0<s) (a : ℕ) :
    HasSum (fun u : ℕ => (((u+1:ℕ):ℂ)^a)*(-(Real.exp (-s):ℂ))^(u+1))
      (cycleKernel (a+1) s:ℂ) := endpointKernelSum hs a

end LongCycle
