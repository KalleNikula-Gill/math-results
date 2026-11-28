import LongCycle.RawOuter

noncomputable section
namespace LongCycle.Series

/-- An explicit threshold in the square-root occupancy range, uniform in
the color count, the cycle cutoff and the degree. -/
theorem effective_occupancy {n k u : ℕ} (hn : 16384 ≤ n) (hk : 2 ≤ k)
    (uc : (u:ℝ) ≤ Real.sqrt n) (up : 0<u) (kc : (k:ℝ) ≤ Real.sqrt n / 4) :
    1-occupancy n k u < 1/10 ∧ relativeIncrement n k u < 1/10 := by
  let r := Real.sqrt (n:ℝ)
  have rp : 128≤r := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr (by exact_mod_cast hn)
  have rpos : 0<r := by linarith
  have rsq : r^2=(n:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have un : (1:ℝ)≤u := by exact_mod_cast up
  have ur : (u:ℝ)≤r := uc
  have kc' : (k:ℝ)≤r/4 := kc
  have rate : r/2≤(n:ℝ)/(2*u) := (le_div_iff₀ (by positivity)).mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left ur rpos.le,rsq])
  have exponent : (k:ℝ)-(n:ℝ)/(2*u) ≤ -(r/4) := by linarith only [rate,kc']
  have fourth := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤128) rp 4
  have sixth := mul_le_mul_of_nonneg_right fourth (sq_nonneg r)
  have expbound := Real.pow_div_factorial_le_exp (x:=r/4) (by positivity) 6
  norm_num [Nat.factorial] at expbound
  have large : 30*r^2 < Real.exp (r/4) := by
    nlinarith only [sixth,expbound,sq_pos_of_pos rpos]
  have small : r^2*Real.exp (-(r/4)) < 1/30 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_lt_iff₀ (Real.exp_pos _)]
    linarith only [large]
  have defect := occupancy_deficit_exponential hk up n
  have bd : (u:ℝ)*(1-occupancy n k u) < 1/30 := by
    calc
      _ ≤ (u:ℝ)*(u*Real.exp ((k:ℝ)-(n:ℝ)/(2*u))) :=
        mul_le_mul_of_nonneg_left defect (Nat.cast_nonneg _)
      _ = (u:ℝ)^2*Real.exp ((k:ℝ)-(n:ℝ)/(2*u)) := by ring
      _ ≤ r^2*Real.exp (-(r/4)) := mul_le_mul
        ((sq_le_sq₀ (Nat.cast_nonneg u) rpos.le).mpr ur) (Real.exp_le_exp.mpr exponent)
        (Real.exp_pos _).le (sq_nonneg _)
      _ < _ := small
  have q1 := occupancy_upper k hk u n
  have de := (le_mul_of_one_le_left (sub_nonneg.mpr q1) un).trans_lt bd
  have numer := (mul_le_mul_of_nonneg_left (sub_le_sub_right (occupancy_upper k hk u (n+1)) _)
    (Nat.cast_nonneg u : (0:ℝ)≤u)).trans_lt bd
  refine ⟨by linarith only [de],?_⟩
  change (u:ℝ)*(occupancy (n+1) k u-occupancy n k u)/occupancy n k u < 1/10
  apply (div_lt_iff₀ (by linarith only [de])).mpr
  linarith only [numer,de]

/-- The four outer-bracket conclusions now have an effective degree
threshold whenever the minimum cycle length is below √n/4. -/
theorem effective_raw_outer_range {n k : ℕ} {c : ℝ} (hn : 16384 ≤ n) (hk : 2≤k)
    (kn : k≤n) (kc : (k:ℝ)≤Real.sqrt n/4) (hc : 12/5≤c) :
    RawOuterRange n k ⌈Real.sqrt n/c⌉₊ := by
  apply raw_outer_range_of_signs (by omega) hc
  intro j hj jc
  have big : 256≤n := by omega
  have sz := powerWeight_cutoff_size (m:=n) (j:=j) big (jc.trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith : (n:ℝ)≤n+1)) (by norm_num)))
  apply raw_outer_from_occupancy hk kn hj sz
  intro u up uu
  have ur : (u:ℝ) ≤ 2*((j:ℝ)+1) := by exact_mod_cast uu
  have sr : (128:ℝ)≤Real.sqrt n :=
    (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr (by exact_mod_cast hn)
  exact effective_occupancy hn hk (by linarith only [ur,jc,sr]) up kc

end LongCycle.Series
