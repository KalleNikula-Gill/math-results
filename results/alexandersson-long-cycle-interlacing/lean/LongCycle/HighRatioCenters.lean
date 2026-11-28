import LongCycle.CappedGeometry
import LongCycle.HighRatioIncrement

noncomputable section
namespace LongCycle.Series

/-- Across adjacent color sizes, the factor ratio is at most sixteen while
the denominator's occupancy lower bound is available. The global upper bound
on the numerator is used only once. -/
theorem conditional_factor_adjacent {n k u v : ℕ} (hk : 2≤k) (kn : k≤n)
    (hu : 0<u) (hv : 0<v) (adj : v≤u+1)
    (Q : 99/100 ≤ (5+8*(u:ℝ)*k/n)*occupancy n k u) :
    occupancyFactor n k v ≤ 16*occupancyFactor n k u := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have up : (0:ℝ)<u := by exact_mod_cast hu
  have gu := occupancyFactor_range hk kn hu
  have gv := occupancyFactor_range hk kn hv
  have vcap : occupancyFactor n k v ≤ v := mul_le_of_le_one_right (Nat.cast_nonneg _) (occupancy_upper k hk v n)
  have vu : (v:ℝ)≤(u:ℝ)+1 := by exact_mod_cast adj
  by_cases single : u=1
  · subst u; norm_num at vu
    have v2 : (v:ℝ)≤2 := by exact_mod_cast vu
    linarith only [vcap,v2,gu.1]
  have u2 : (2:ℝ)≤u := by exact_mod_cast (show 2≤u by omega)
  have eq : (5/(u:ℝ)+8*(k:ℝ)/n)*occupancyFactor n k u = (5+8*(u:ℝ)*k/n)*occupancy n k u := by
    dsimp [occupancyFactor]; field_simp
  have bounds : (5/(u:ℝ)+8*(k:ℝ)/n)*occupancyFactor n k v ≤ 31/2 := by
    have left := mul_le_mul_of_nonneg_left (vcap.trans vu) (show 0≤5/(u:ℝ) by positivity)
    have top : 5/(u:ℝ)*((u:ℝ)+1)≤15/2 := by field_simp; linarith
    have right := mul_le_mul_of_nonneg_left gv.2 (show 0≤8*(k:ℝ)/n by positivity)
    have ex : 8*(k:ℝ)/n*((n:ℝ)/k)=8 := by field_simp
    rw [ex] at right
    linarith only [left,top,right]
  rw [←eq] at Q
  have g0 := zero_le_one.trans gu.1
  have a := mul_le_mul_of_nonneg_right Q (zero_le_one.trans gv.1)
  have b := mul_le_mul_of_nonneg_right bounds g0
  nlinarith only [a,b,g0]

private theorem log16cap : (16:ℝ)≤Real.exp (14/5) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤14/5) 11
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem local_center_shift {n k : ℕ} (hk : 2≤k) (kn : k≤n)
    (Q : ∀ u : ℕ, 0<u → (u:ℝ)≤2*Real.sqrt n → 99/100 ≤ (5+8*(u:ℝ)*k/n)*occupancy n k u)
    (j : ℕ) (hj : 0<j) (cut : (j:ℝ)+1≤2*Real.sqrt n) :
    |occupancyCenter n k j-powerCenter (n-1) j| ≤ 14/5 := by
  have bound {u v : ℕ} (hu : 0<u) (hv : 0<v) (adj : v≤u+1) (uc : (u:ℝ)≤2*Real.sqrt n) :
      Real.log (occupancyFactor n k v)-Real.log (occupancyFactor n k u) ≤ 14/5 := by
    have up := zero_lt_one.trans_le (occupancyFactor_range hk kn hu).1
    have vp := zero_lt_one.trans_le (occupancyFactor_range hk kn hv).1
    rw [←Real.log_div vp.ne' up.ne',Real.log_le_iff_le_exp (div_pos vp up)]
    exact ((div_le_iff₀ up).mpr (conditional_factor_adjacent hk kn hu hv adj (Q u hu uc))).trans log16cap
  have a := bound hj (show 0<j+1 by omega) le_rfl (by linarith)
  have b := bound (show 0<j+1 by omega) hj (by omega) (by exact_mod_cast cut)
  unfold occupancyCenter
  rw [abs_le]
  constructor <;> linarith only [a,b]

/-- Far to the right in color count, the raw center is at most √n and the
logarithm of the whole color-factor range contributes at most another √n. -/
theorem far_center_bound {n k u : ℕ} (hk : 2≤k) (kn : k≤n) (hn : 256≤n)
    (moving : Real.sqrt n≤4*(k:ℝ)) (far : Real.sqrt n≤u) :
    occupancyCenter n k u ≤ 2*Real.sqrt n := by
  let r := Real.sqrt (n:ℝ)
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have rb : 16≤r := (Real.le_sqrt (by norm_num) np.le).mpr (by exact_mod_cast hn)
  have rp : 0<r := by linarith
  have r2 : r^2=(n:ℝ) := Real.sq_sqrt np.le
  change r≤(u:ℝ) at far
  have up := rp.trans_le far
  have hu : 0<u := by exact_mod_cast up
  change r≤4*(k:ℝ) at moving
  have L : (n:ℝ)/k≤4*r := (div_le_iff₀ kp).mpr (by nlinarith only [mul_le_mul_of_nonneg_left moving rp.le,r2])
  have expbig : 4*r≤Real.exp r := by
    have h := Real.add_one_le_exp (r/2)
    have hs := (sq_le_sq₀ (show 0≤r/2+1 by linarith) (Real.exp_pos _).le).mpr h
    rw [←Real.exp_nat_mul,show ((2:ℕ):ℝ)*(r/2)=r by push_cast; ring] at hs
    nlinarith only [hs,mul_le_mul_of_nonneg_right rb rp.le,rp]
  have top := (Real.log_le_iff_le_exp (zero_lt_one.trans_le (occupancyFactor_range hk kn (by omega : 0<u+1)).1)).mpr
    (((occupancyFactor_range hk kn (by omega : 0<u+1)).2.trans L).trans expbig)
  have bot := Real.log_nonneg (occupancyFactor_range hk kn hu).1
  have pcap : powerCenter (n-1) u≤r := by
    have lo := Real.log_le_sub_one_of_pos (show 0<((u:ℝ)+1)/u by positivity)
    have eq : ((u:ℝ)+1)/u-1=1/u := by field_simp; ring
    rw [eq] at lo
    have h := mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg (n-1) : (0:ℝ)≤(n-1:ℕ))
    rw [mul_one_div] at h
    apply h.trans ((div_le_iff₀ up).mpr ?_)
    rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    nlinarith only [r2,mul_le_mul_of_nonneg_left far rp.le]
  unfold occupancyCenter
  change _≤2*r
  linarith only [top,bot,pcap]

end LongCycle.Series
