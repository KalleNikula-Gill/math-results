import LongCycle.MovingPhase

noncomputable section
namespace LongCycle
open Complex Filter
open scoped BigOperators

/-- Every normalized single-cycle polynomial of order up to k has exponential
decay in the large-coordinate range, uniformly in its order. -/
theorem high_coordinate_kernel {s : ℝ} {j k : ℕ} (hs : 100≤s)
    (hk : 2*(k:ℝ)≤s) (hj : 1≤j) (hjk : j≤k) : |cycleKernel j s| ≤ 2*Real.exp (-s) := by
  have sp : 0<s := by linarith
  by_cases one : j=1
  · subst j
    have h := cycleKernel_factorial_bound sp.le 1 (by norm_num)
    norm_num at h
    linarith [Real.exp_pos (-s)]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  have ap : 1≤a := by omega
  let f (b : ℕ) : ℂ := (b:ℂ)^a*(-(Real.exp (-s):ℂ))^b
  let q := Real.exp (-s/2)
  have qp : 0 < q := Real.exp_pos _
  have qh : q ≤ 1/2 := by
    dsimp only [q]
    rw [neg_div,Real.exp_neg,←one_div,one_div_le_one_div (Real.exp_pos _) (by norm_num)]
    linarith only [Real.add_one_le_exp (s/2),hs]
  have hh : HasSum f (scaledValue (a+1) (a+1) s:ℂ) := single_fourier sp a ap
  have val := hh.summable.tsum_eq_zero_add
  have zero : f 0=0 := by simp [f,show a ≠ 0 by omega]
  rw [zero,zero_add,hh.tsum_eq] at val
  have bound (b : ℕ) : ‖f (b+1)‖ ≤ Real.exp (-s) * q^b := by
    have an : 2*(a:ℝ) ≤ s := by
      have ac : (a:ℝ) ≤ k := by exact_mod_cast (show a ≤ k by omega)
      linarith
    have ib : (0:ℝ)≤b := Nat.cast_nonneg b
    have pw : ((b:ℝ)+1)^a ≤ Real.exp (s/2)^b := by
      calc
        _ ≤ Real.exp (b:ℝ)^a := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
        _ ≤ _ := by rw [←Real.exp_nat_mul,←Real.exp_nat_mul,Real.exp_le_exp]; nlinarith only [mul_nonneg ib (show 0≤s/2-(a:ℝ) by linarith)]
    have eq : Real.exp (s/2)*Real.exp (-s)=q := by rw [←Real.exp_add]; dsimp [q]; congr 1; ring
    dsimp only [f]
    rw [norm_mul,norm_pow,norm_pow,norm_neg,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Nat.cast_succ,pow_succ]
    calc
      _ ≤ Real.exp (s/2)^b * (Real.exp (-s)^b * Real.exp (-s)) :=
        mul_le_mul_of_nonneg_right pw (by positivity)
      _ = _ := by rw [←eq,mul_pow]; ring
  have sg := (hasSum_geometric_of_lt_one qp.le (by linarith : q<1)).mul_left (Real.exp (-s))
  have absle := tsum_of_norm_bounded sg bound
  change |(if a+1=1 then _ else scaledValue (a+1) (a+1) s)| ≤ _
  rw [if_neg (by omega)]
  rw [←Real.norm_eq_abs,←Complex.norm_real,val]
  apply absle.trans
  have qf : 0<1-q := by linarith
  rw [←div_eq_mul_inv,div_le_iff₀ qf]
  nlinarith only [mul_nonneg (Real.exp_nonneg (-s)) (show 0≤1-2*q by linarith)]

/-- No fixed-cutoff hypothesis is needed on the high-coordinate disk. -/
theorem high_coordinate_polynomial {k : ℕ} {s : ℝ} (hs : 100≤s) (hk : 2*(k:ℝ)≤s)
    {z : ℂ} (hz : ‖z‖ ≤ movingRadius s) :
    ‖((truncatedCycles k s).map Complex.ofRealHom).eval z‖ ≤ Real.log 2 := by
  let A := 2*Real.exp (-s)*(12/5:ℝ)^k
  let term (j : ℕ) := if j=0 then (0:ℂ) else (cycleKernel j s : ℂ)*z^j/(j.factorial:ℂ)
  have sp : 0<s := by linarith
  have a0 : 0≤A := by dsimp [A]; positivity
  have z0 : ‖z‖ ≤ (12/5)*(s/2) := by linarith only [(moving_radius_geometry hs).2.1,hz]
  have eq : ((truncatedCycles k s).map Complex.ofRealHom).eval z = ∑ j ∈ Finset.range k, term j := by
    simp only [truncatedCycles,Polynomial.map_sum,Polynomial.eval_finset_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases a : j=0 <;> simp [term,a,Polynomial.eval_monomial,div_mul_eq_mul_div]
  have b (j : ℕ) (hj : j ∈ Finset.range k) : ‖term j‖ ≤ A*((s/2)^j/(j.factorial:ℝ)) := by
    by_cases j0 : j=0
    · simp [term,j0]; exact a0
    have jk := (Finset.mem_range.mp hj).le
    have krn := high_coordinate_kernel hs hk (show 1≤j by omega) jk
    have zup := pow_le_pow_left₀ (norm_nonneg z) z0 j
    rw [mul_pow] at zup
    have zm := zup.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 12/5) jk)
      (pow_nonneg (by positivity) j))
    simp only [term,if_neg j0,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow,Complex.norm_natCast]
    rw [←mul_div_assoc,div_le_div_iff_of_pos_right (by positivity)]
    convert mul_le_mul krn zm (pow_nonneg (norm_nonneg z) _) (by positivity) using 1
    dsimp [A]; ring
  have partialSum := Finset.sum_le_sum b
  rw [←Finset.mul_sum] at partialSum
  have ee : (12/5:ℝ) ≤ Real.exp (9/10) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤9/10) 4)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have ec : A*Real.exp (s/2) ≤ 2*Real.exp (-s/20) := by
    have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ee k) (Real.exp_nonneg (-s))
    rw [←Real.exp_nat_mul,←Real.exp_add] at t
    calc
      _ ≤ 2*Real.exp (-s+(k:ℝ)*(9/10))*Real.exp (s/2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        dsimp [A]; linarith only [t]
      _ = 2*Real.exp ((-s+(k:ℝ)*(9/10))+s/2) := by rw [Real.exp_add (-s+(k:ℝ)*(9/10)) (s/2)]; ring
      _ ≤ _ := by gcongr; linarith only [hk]
  have expo : 2*Real.exp (-s/20) ≤ Real.log 2 := by
    rw [neg_div,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have e5 : 6≤Real.exp (s/20) := by linarith only [hs,Real.add_one_le_exp (s/20)]
    have lhalf : 1/2 ≤ Real.log 2 := by have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2); norm_num at h; linarith
    nlinarith only [mul_le_mul lhalf e5 (by norm_num) (by linarith)]
  rw [eq]
  exact (norm_sum_le ..).trans (partialSum.trans ((mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (by positivity : 0≤s/2) k) a0).trans (ec.trans expo)))

/-- The high-coordinate sign test with a single finite-degree threshold and
no fixed-cutoff asymptotic. -/
theorem uniform_high_coordinate_middle {m n : ℕ} (hm : 1≤m) (hn : 256≤n) {s : ℝ}
    (hs : 100≤s) (hk : 2*((m+1:ℕ):ℝ)≤s) (sz : s≤14/5*Real.sqrt n) :
    HalfAngularErrors n m s :=
  moving_phase_of_small hm hn hs sz (fun _ hz => high_coordinate_polynomial hs hk hz)

/-- The original largest band constant is also valid for every cutoff here. -/
theorem uniform_high_coordinate_middle_three {m n : ℕ} (hm : 1≤m) (hn : 256≤n) {s : ℝ}
    (hs : 100≤s) (hk : 2*((m+1:ℕ):ℝ)≤s) (sz : s≤3*Real.sqrt n) :
    HalfAngularErrors n m s :=
  moving_phase_of_small_three hm hn hs sz (fun _ hz => high_coordinate_polynomial hs hk hz)

end LongCycle
