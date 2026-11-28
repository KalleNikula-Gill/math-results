import LongCycle.EndpointVertical
import LongCycle.EndpointPhase

noncomputable section
namespace LongCycle
open Real

private theorem endpoint_exp_recip {x : ℝ} (hx : x<1) : Real.exp x ≤ 1/(1-x) := by
  have h := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h
  have h' : 1-x ≤ 1/Real.exp x := by rw [one_div]; linarith only [h]
  have out := (le_div_iff₀ (Real.exp_pos _)).mp h'
  exact (le_div_iff₀ (by linarith : 0<1-x)).mpr (by linarith only [out])

theorem endpoint_radius_power {s : ℝ} (hs : 0<s) (m : ℕ) :
    (‖pole s 0‖/s)^m ≤ Real.exp ((m:ℝ)*Real.pi^2/(2*s^2)) := by
  let y := Real.pi^2/(2*s^2)
  have h : ‖pole s 0‖/s ≤ 1+y := by
    calc
      _ = (2*s*‖pole s 0‖)/(2*s^2) := by field_simp
      _ ≤ (2*s^2+Real.pi^2)/(2*s^2) := div_le_div_of_nonneg_right
        (by nlinarith only [sq_nonneg (‖pole s 0‖-s),radius_sq s]) (by positivity)
      _ = _ := by dsimp [y]; field_simp
  have expY : 1+y ≤ Real.exp y := by linarith only [Real.add_one_le_exp y]
  have H := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hs.le) (h.trans expY) m
  rw [←Real.exp_nat_mul] at H
  dsimp [y] at H
  simpa [mul_div_assoc] using H

/-- A single uniform endpoint comparison for every nonsingle-cycle pair,
independent of whether the cutoff grows with n. -/
theorem moving_endpoint_phase {n k : ℕ} {c : ℝ} (hn : 256≤n) (hk : 11≤k)
    (hkn : 2*k-1≤n) (hc : 12/5 ≤ c) :
    |principalPhase n (k-1) (endpointCoordinate n c) -
       (endpointIndex n c : ℝ)*Real.pi| ≤ 3/4 := by
  let m := k-1
  let s := endpointCoordinate n c
  let y := (m:ℝ)*Real.pi^2/(2*s^2)
  have hm : 10≤m := by dsimp [m]; omega
  have mN : 2*(m:ℝ)≤n := by exact_mod_cast (by dsimp [m]; omega : 2*m≤n)
  have N : (256:ℝ)≤n := by exact_mod_cast hn
  have r16 : (16:ℝ)≤Real.sqrt n := Real.le_sqrt_of_sq_le (by norm_num; exact hn)
  have r2 := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ)≤n)
  have sg : 2*Real.sqrt n ≤ s := (endpoint_geometry hn hc).2.2.1
  have s32 : 32≤s := by linarith only [sg,r16]
  have sp : 0<s := by linarith only [s32]
  have scale := (sq_le_sq₀ (by positivity : 0≤2*Real.sqrt n) sp.le).mpr sg
  rw [mul_pow,r2] at scale
  have pBound : Real.pi ≤ 63/20 := Real.pi_lt_d2.le.trans (by norm_num)
  have psq : Real.pi^2 ≤ 10 := ((sq_le_sq₀ Real.pi_pos.le (by norm_num)).mpr pBound).trans (by norm_num)
  have prod := mul_le_mul_of_nonneg_left psq (Nat.cast_nonneg m)
  have ybig : y≤5/8 := (div_le_iff₀ (by positivity)).mpr (by linarith only [prod,mN,scale])
  have sinv : 1/s ≤ 1/32 := one_div_le_one_div_of_le (by norm_num) s32
  have base := principalP_vertical_bound m (by omega) sp
  have radius := endpoint_radius_power sp m
  have calcP {Q D : ℝ} (hQ : 0≤Q) (hR : Real.exp y ≤ Q) (hD : (2/5)/Real.sqrt m ≤ D) :
      |(principalP m s).im| ≤ (63/20)*Q*(1/32+D) := by
    refine base.trans (mul_le_mul (mul_le_mul pBound (radius.trans hR) (by positivity) (by norm_num))
      (add_le_add sinv hD) (by positivity) (by positivity))
  have minor {a : ℝ} (ha : 0<a) (h : a^2≤(m:ℝ)) :
      (2/5)/Real.sqrt m ≤ (2/5)/a := div_le_div_of_nonneg_left (by norm_num) ha (Real.le_sqrt_of_sq_le h)
  have corr : |(principalP m s).im| ≤ 13/20 := by
    by_cases m16 : m≤16
    · have t : (m:ℝ)≤16 := by exact_mod_cast m16
      have yy : y≤1/10 := (div_le_iff₀ (by positivity)).mpr (by linarith only [prod,t,scale,N])
      have ex := (Real.exp_le_exp.mpr yy).trans (endpoint_exp_recip (by norm_num : (1/10:ℝ)<1))
      have low3 : (3:ℝ)^2≤m := by norm_num; exact_mod_cast (by omega : 9≤m)
      have p := calcP (by norm_num) ex (minor (by norm_num : (0:ℝ)<3) low3)
      linarith only [p]
    by_cases m64 : m≤64
    · have t : (m:ℝ)≤64 := by exact_mod_cast m64
      have yy : y≤1/3 := (div_le_iff₀ (by positivity)).mpr (by linarith only [prod,t,scale,N])
      have ex := (Real.exp_le_exp.mpr yy).trans (endpoint_exp_recip (by norm_num : (1/3:ℝ)<1))
      have low4 : (4:ℝ)^2≤m := by norm_num; exact_mod_cast (by omega : 16≤m)
      have p := calcP (by norm_num) ex (minor (by norm_num : (0:ℝ)<4) low4)
      linarith only [p]
    · have el := pow_le_pow_left₀ (Real.exp_pos _).le (endpoint_exp_recip (by norm_num : (5/32:ℝ)<1)) 4
      rw [←Real.exp_nat_mul] at el
      norm_num at el
      have e2 : Real.exp (5/8:ℝ) ≤ 2 := by linarith only [el]
      have low8 : (8:ℝ)^2≤m := by norm_num; exact_mod_cast (by omega : 64≤m)
      have p := calcP (by norm_num) ((Real.exp_le_exp.mpr ybig).trans e2)
        (minor (by norm_num : (0:ℝ)<8) low8)
      linarith only [p]
  have angle := (moving_endpoint_angles hn hc).1
  rw [principalPhase,add_sub_right_comm]
  exact (abs_add_le _ _).trans (by linarith only [angle,corr])

/-- With one common cutoff, the complete phase comparison is uniform even
in the small-k cases as soon as n≥400. -/
theorem endpoint_phase_all_cutoffs {n k : ℕ} {c : ℝ} (hn : 400≤n)
    (hkn : 2*k-1≤n) (hc : 12/5 ≤ c) :
    |principalPhase n (k-1) (endpointCoordinate n c) -
       (endpointIndex n c : ℝ)*Real.pi| ≤ 3/4 := by
  have h256 : 256≤n := by omega
  by_cases hk : 11≤k
  · exact moving_endpoint_phase h256 hk hkn hc
  have hr : (20:ℝ)≤Real.sqrt n := Real.le_sqrt_of_sq_le (by norm_num; exact hn)
  have hg := (endpoint_geometry h256 hc).2.2.1
  have hs : 40≤endpointCoordinate n c := by linarith only [hr,hg]
  have bound := (Complex.abs_im_le_norm _).trans (principalP_small_cutoff hs (by omega : k-1≤9))
  have angle := (moving_endpoint_angles h256 hc).1
  rw [principalPhase,add_sub_right_comm]
  exact (abs_add_le _ _).trans (by linarith only [bound,angle])

end LongCycle
