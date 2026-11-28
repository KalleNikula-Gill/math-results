import LongCycle.RawOuter

noncomputable section
namespace LongCycle.Series
open scoped BigOperators

/-- A common elementary upper bound for the occupancy defect and the
numerator of the relative increment; the latter uses the one-ball update. -/
theorem occupancy_and_step_bound {n k u : ℕ} (hk : 2≤k) (hn : k≤n) (hu : 0<u) :
    let B := (u:ℝ)*2^(k-1)*Real.exp (-((n:ℝ)/(2*u)))
    1-occupancy n k u ≤ B ∧ (u:ℝ)*(occupancy (n+1) k u-occupancy n k u) ≤ B := by
  let A := (2:ℝ)^(k-1)
  let z := (1-1/(2*(u:ℝ)))
  have up : (0:ℝ)<u := by exact_mod_cast hu
  have one : (1:ℝ)≤u := by exact_mod_cast hu
  have zp : 0≤z := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have expz : z^n ≤ Real.exp (-((n:ℝ)/(2*u))) := by
    have h := Real.add_one_le_exp (-(1/(2*(u:ℝ))))
    have e := pow_le_pow_left₀ zp (show z≤Real.exp (-(1/(2*(u:ℝ)))) by dsimp [z]; linarith only [h]) n
    rw [←Real.exp_nat_mul] at e
    convert e using 2
    ring
  have common := mul_le_mul_of_nonneg_left expz (by positivity : 0≤(u:ℝ)*A)
  change 1-occupancy n k u ≤ (u:ℝ)*A*_ ∧ _ ≤ (u:ℝ)*A*_
  refine ⟨(occupancy_deficit_sharp hk u n hu).trans common,?_⟩
  refine le_trans ?_ common
  rw [binomial_occupancy_update hk (by omega) hu,Finset.sum_range_succ']
  simp only [Nat.cast_zero,zero_div,zero_pow (by omega : k-1≠0),mul_zero,zero_mul,add_zero]
  have eqn : n+1-k=n-(k-1) := by omega
  rw [eqn]
  calc
    _ ≤ ∑ _i ∈ Finset.range u, A*z^n := by
      apply Finset.sum_le_sum
      intro i hi
      let b := i+1
      let x := (b:ℝ)/u
      have bp : 1≤b := Nat.succ_pos _
      have bu : b≤u := Finset.mem_range.mp hi
      have xr : x∈Set.Icc 0 1 := ⟨by dsimp [x]; positivity,
        (div_le_one up).mpr (by exact_mod_cast bu)⟩
      have xl : 1/(u:ℝ)≤x := div_le_div_of_nonneg_right (by exact_mod_cast bp) up.le
      have leterm : binMass n (k-1) x*(1/2:ℝ)^(k-1)*1^(n-(k-1))
          ≤ ∑ j ∈ Finset.range (n+1), binMass n j x*(1/2:ℝ)^j*1^(n-j) :=
        Finset.single_le_sum (f:=fun j : ℕ => binMass n j x*(1/2:ℝ)^j*1^(n-j))
          (fun j _ => mul_nonneg (mul_nonneg (binMass_nonneg xr n j) (by positivity)) (by positivity))
          (Finset.mem_range.mpr (show k-1<n+1 by omega))
      rw [binMass_moment,one_pow,mul_one] at leterm
      have back : A*(1/2:ℝ)^(k-1)=1 := by dsimp [A]; rw [←mul_pow]; norm_num
      have posbase : 0≤x*(1/2)+(1-x)*1 := by linarith [xr.2]
      have base : x*(1/2)+(1-x)*1≤z := by dsimp [z]; linarith only [xl,show 1/(2*(u:ℝ))=(1/(u:ℝ))/2 by ring]
      have pk : binMass n (k-1) x ≤ A*z^n := by
        have h := mul_le_mul_of_nonneg_left leterm (by positivity : 0≤A)
        have zt := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ posbase base n) (by positivity : 0≤A)
        calc
          _ = A*(binMass n (k-1) x*(1/2:ℝ)^(k-1)) := by rw [mul_left_comm A,back,mul_one]
          _ ≤ _ := h.trans zt
      exact (mul_le_of_le_one_right (binMass_nonneg xr n (k-1)) (occupancy_upper k hk _ _)).trans pk
    _ = (u:ℝ)*A*z^n := by simp [mul_assoc]

private theorem small_tail_numerics {n j u : ℕ} (hn : 288≤n) (hu : 0<u)
    (hj : (j:ℝ)<Real.sqrt n/3) (uu : u≤2*(j+1)) :
    (u:ℝ)*512*Real.exp (-((n:ℝ)/(2*u))) < 2/25 := by
  have u0 : (0:ℝ)<u := by exact_mod_cast hu
  have un : (u:ℝ)≤2*((j:ℝ)+1) := by exact_mod_cast uu
  have exp11 : (89600:ℝ)<Real.exp (23/2) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤23/2) 24
    norm_num [Finset.sum_range_succ,Nat.factorial] at h
    linarith only [h]
  rw [Real.exp_neg,←div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
  by_cases tiny : j≤5
  · have a : (u:ℝ)≤12 := by exact_mod_cast (show u≤12 by omega)
    have rate : 23/2 ≤ (n:ℝ)/(2*u) := (le_div_iff₀ (by positivity)).mpr
      (by linarith [show (288:ℝ)≤n by exact_mod_cast hn])
    linarith only [a,exp11.trans_le (Real.exp_le_exp.mpr rate)]
  · have jj : (6:ℝ)≤j := by exact_mod_cast (show 6≤j by omega)
    have jr := (sq_lt_sq₀ (by positivity : 0≤3*(j:ℝ)) (Real.sqrt_nonneg (n:ℝ))).mpr
        (show 3*(j:ℝ)<Real.sqrt n by linarith only [hj])
    rw [Real.sq_sqrt (Nat.cast_nonneg n)] at jr
    have rate : 23/2+((j:ℝ)-6) ≤ (n:ℝ)/(2*u) := (le_div_iff₀ (by positivity)).mpr (by
      have p := mul_le_mul_of_nonneg_left un (show 0≤2*(23/2+((j:ℝ)-6)) by linarith)
      nlinarith only [jr,p,mul_nonneg (show 0≤(j:ℝ)-6 by linarith) (show 0≤5*(j:ℝ)+2 by positivity),jj])
    have grow := Real.add_one_le_exp ((j:ℝ)-6)
    have ex := Real.exp_le_exp.mpr rate
    rw [Real.exp_add] at ex
    have lg := mul_lt_mul_of_pos_right exp11 (Real.exp_pos ((j:ℝ)-6))
    linarith only [ex,lg,grow,un,jj]

/-- The original outer sign conditions for every small cutoff above the
finite certificate, including all moving indices at the boundary. -/
theorem small_cutoff_outer {n k : ℕ} (hn : 288≤n) (hk : 2≤k) (ku : k≤10) :
    RawOuterRange n k ⌈Real.sqrt n/3⌉₊ := by
  apply raw_outer_range_at_indices (by omega) (by norm_num)
  intro j hj idx
  have jc := Nat.lt_ceil.mp idx
  have sz := powerWeight_cutoff_size (m:=n) (j:=j) (by omega)
    (show (j:ℝ)≤5/12*Real.sqrt ((n:ℝ)+1) by
      have := Real.sqrt_le_sqrt (show (n:ℝ)≤n+1 by linarith)
      linarith [Real.sqrt_nonneg (n:ℝ)])
  apply raw_outer_from_occupancy hk (by omega) hj sz
  intro u up uu
  have tiny := small_tail_numerics hn up jc uu
  have two : (2:ℝ)^(k-1)≤512 := by
    convert pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (show k-1≤9 by omega) using 1
    norm_num
  have s := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left two (Nat.cast_nonneg u))
    (Real.exp_pos (-((n:ℝ)/(2*u)))).le).trans_lt tiny
  obtain ⟨defect,step⟩ := occupancy_and_step_bound (n:=n) hk (by omega) up
  have d := defect.trans_lt s
  have t := step.trans_lt s
  refine ⟨by linarith only [d],?_⟩
  apply (div_lt_iff₀ (by linarith only [d] : 0<occupancy n k u)).mpr
  linarith only [t,d]

end LongCycle.Series
