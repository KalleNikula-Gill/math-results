import LongCycle.TwoCycleCenters

noncomputable section
namespace LongCycle.Series
open Real
open scoped BigOperators

/-- Uniform curvature down to n=256. The largest ceiling loss is at J=8. -/
theorem occupancy_index_size_256 {n : ℕ} (hn : 256 ≤ n) :
    (881/200:ℝ)*(endpointIndex n (12/5) : ℝ)^2 ≤ ((n-1:ℕ):ℝ) := by
  let r := Real.sqrt n
  let J : ℕ := endpointIndex n (12/5)
  have n256 : (256:ℝ)≤n := by exact_mod_cast hn
  have r2 : r^2 = (n:ℝ) := Real.sq_sqrt (by positivity)
  have non : 0 ≤ r := Real.sqrt_nonneg _
  have hi : (J:ℝ) < r/(12/5)+1 := Nat.ceil_lt_add_one (by positivity)
  change (881/200:ℝ)*(J:ℝ)^2 ≤ _
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  by_cases J7 : J≤7
  · have z : (J:ℝ)≤7 := by exact_mod_cast J7
    nlinarith only [n256, (sq_le_sq₀ (Nat.cast_nonneg J) (by norm_num)).mpr z]
  by_cases J8 : J=8
  · rw [J8,Nat.cast_ofNat] at hi ⊢
    have hr : 84/5 < r := by linarith only [hi]
    have H : (282:ℝ)<n := by
      nlinarith only [(sq_lt_sq₀ (by norm_num) non).mpr hr,r2]
    have hN : 283 ≤ n := by exact_mod_cast H
    have hN' : (283:ℝ) ≤ n := by exact_mod_cast hN
    linarith only [hN']
  · have J9 : 9 ≤ J := by omega
    have J9' : (9:ℝ) ≤ J := by exact_mod_cast J9
    have A : (32/15)*(J:ℝ) ≤ r := by linarith only [hi,J9']
    have S := (sq_le_sq₀ (by positivity : 0≤(32/15)*(J:ℝ)) non).mpr A
    rw [mul_pow,r2] at S
    have S9 := (sq_le_sq₀ (by norm_num : (0:ℝ)≤9) (Nat.cast_nonneg J)).mpr J9'
    nlinarith only [S,S9]

theorem occupancy_outer_size_256 {n j : ℕ} (hn : 256≤n) (hj : j<endpointIndex n (12/5)) :
    (881/200:ℝ)*((j:ℝ)+1)^2 ≤ ((n-1:ℕ):ℝ) := by
  have hle : (j:ℝ)+1 ≤ endpointIndex n (12/5) := by exact_mod_cast hj
  exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (by positivity)).mpr hle)
    (by norm_num : (0:ℝ)≤881/200)).trans (occupancy_index_size_256 hn)

private theorem one_charge_exp : Real.exp (-(581/200:ℝ)) ≤ 11/200 := by
  rw [Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤581/200) 12
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

private theorem power_gap_256 {n j u : ℕ} (hu : 0<u) (huj : u≤j)
    (size : (881/200:ℝ)*((j:ℝ)+1)^2 ≤ ((n-1:ℕ):ℝ)) :
    881/200 ≤ powerCenter (n-1) u-powerCenter (n-1) (u+1) := by
  have hle : (u:ℝ)+1 ≤ (j:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right huj 1
  have sq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hle
  exact ((le_div_iff₀ (by positivity : (0:ℝ)<((u:ℝ)+1)^2)).mpr
    (by linarith only [sq,size])).trans (powerCenter_gap (n-1) hu)

theorem occupancyCenters_separated_256 {n k j : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k)
    (h256 : 256≤n) (hj : 0<j) (hjJ : j<endpointIndex n (12/5)) :
    441/200 ≤ occupancyCenter n k j-occupancyCenter n k (j+1) := by
  have sep := power_gap_256 hj le_rfl (occupancy_outer_size_256 h256 hjJ)
  have h := abs_le.mp (occupancyCenter_comparison hk hn h3 hj)
  have h' := abs_le.mp (occupancyCenter_comparison hk hn h3 (show 0<j+1 by omega))
  linarith only [sep,h.1,h'.2]

theorem occupancy_outer_above_256 {n k j : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k)
    (h256 : 256≤n) (hj : 0<j) (hjJ : j<endpointIndex n (12/5)) :
    endpointCoordinate n (12/5)+2/5 < occupancyCenter n k j := by
  have jp : (0:ℝ)<j := by exact_mod_cast hj
  have size := occupancy_outer_size_256 h256 hjJ
  have ln := Real.le_log_one_add_of_nonneg (one_div_nonneg.mpr jp.le)
  rw [show 1+1/(j:ℝ)=((j:ℝ)+1)/j by field_simp,
    show 2*(1/(j:ℝ))/(1/j+2)=2/(2*(j:ℝ)+1) by field_simp; ring] at ln
  have base : (n:ℝ)/((j:ℝ)+1)+3/2 < powerCenter (n-1) j := by
    calc
      _ < ((n-1:ℕ):ℝ)*(2/(2*(j:ℝ)+1)) := by
        rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at size ⊢
        have h₁ : 0<(j:ℝ)+1 := by positivity
        have h₂ : 0<2*(j:ℝ)+1 := by positivity
        field_simp
        nlinarith only [size,jp,sq_nonneg (j:ℝ)]
      _ ≤ _ := mul_le_mul_of_nonneg_left ln (by positivity)
  have h := abs_le.mp (occupancyCenter_comparison hk hn h3 hj)
  have C : endpointCoordinate n (12/5) ≤ (n:ℝ)/((j:ℝ)+1) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by positivity : (0:ℝ)<(j:ℝ)+1) (by exact_mod_cast hjJ)
  linarith only [base,h.1,C]

/-- Pay the ratio of occupancy factors once over a whole tail, even when the
number of steps grows.  This covers every unrestricted analytic degree. -/
theorem occupancy_outer_tails_256 {n k j : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k)
    (h256 : 256≤n) (hj : 0<j) (hjJ : j<endpointIndex n (12/5)) {s : ℝ}
    (hs : s ∈ Set.Icc (occupancyCenter n k j-2/5) (occupancyCenter n k j+2/5)) :
    (∀ i<j, occupancyWeight n k (j-1-i) s ≤
      occupancyWeight n k j s*(33/200)*(11/200:ℝ)^i) ∧
    (∀ i : ℕ, occupancyWeight n k (i+(j+2)) s ≤
      occupancyWeight n k (j+1) s*(33/200)*(11/200:ℝ)^i) := by
  let b : ℝ := 11/200
  let p (u : ℕ) := powerWeight (n-1) u s
  have size := occupancy_outer_size_256 h256 hjJ
  have cmp := abs_le.mp (occupancyCenter_comparison hk hn h3 hj)
  have back (u : ℕ) (hu : u<j) : p u ≤ p (u+1)*b := by
    by_cases z : u=0
    · subst u
      have nz : n-1 ≠ 0 := by omega
      have pos : 0 ≤ p 1*b := mul_nonneg (powerWeight_nonneg _ _ _) (by norm_num [b])
      simpa [p,powerWeight,zero_pow nz] using pos
    have up : 0<u := by omega
    have gap := power_gap_256 up hu.le size
    have mono := powerCenter_antitone (n-1) (by omega : 0<u+1) (show u+1≤j by omega)
    have d : s-powerCenter (n-1) u ≤ -(581/200:ℝ) := by linarith only [gap,mono,cmp.2,hs.2]
    exact (powerWeight_back (n-1) up s).le.trans <| mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr d).trans one_charge_exp) (powerWeight_nonneg _ _ _)
  have fwd (u : ℕ) (hu : j+1≤u) : p (u+1) ≤ p u*b := by
    have gap := power_gap_256 hj le_rfl size
    have mono := powerCenter_antitone (n-1) (by omega : 0<j+1) hu
    have d : powerCenter (n-1) u-s ≤ -(581/200:ℝ) := by linarith only [gap,mono,cmp.1,hs.1]
    exact (powerWeight_step (n-1) (by omega : 0<u) s).le.trans <| mul_le_mul_of_nonneg_left
      ((Real.exp_le_exp.mpr d).trans one_charge_exp) (powerWeight_nonneg _ _ _)
  have left (i : ℕ) (hi : i≤j) : p (j-i) ≤ p j*b^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have st := back (j-(i+1)) (by omega)
      rw [show j-(i+1)+1=j-i by omega] at st
      exact st.trans (by simpa only [pow_succ,mul_assoc] using
        mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num [b] : 0≤b))
  have right (i : ℕ) : p (j+1+i) ≤ p (j+1)*b^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have tt := mul_le_mul_of_nonneg_right ih (by norm_num [b] : 0 ≤ b)
      exact (fwd (j+1+i) (by omega)).trans (by simpa only [pow_succ,mul_assoc] using tt)
  have charge {v u i : ℕ} (hv : 0<v) (h : p u ≤ p v*b^(i+1)) :
      occupancyWeight n k u s ≤ occupancyWeight n k v s*(33/200)*(11/200:ℝ)^i := by
    have gu : occupancyFactor n k u ≤ 3 := by
      by_cases z : u=0
      · simp [z,occupancyFactor]
      · exact (occupancyFactor_bounds hk hn h3 (show 0<u by omega)).2
    have gv := (occupancyFactor_bounds hk hn h3 hv).1
    have pw : 0 ≤ p u := powerWeight_nonneg _ _ _
    have pb : 0 ≤ (11/200:ℝ)^i := by positivity
    have pp := mul_nonneg (powerWeight_nonneg (n-1) v s) (sub_nonneg.mpr gv)
    change 0 ≤ p v*(occupancyFactor n k v-1) at pp
    change p u*occupancyFactor n k u ≤ (p v*occupancyFactor n k v)*(33/200)*(11/200:ℝ)^i
    rw [pow_succ] at h; dsimp [b] at h
    nlinarith only [mul_le_mul_of_nonneg_left gu pw,h,mul_nonneg pp pb]
  constructor
  · intro i hi
    exact charge hj (by simpa only [show j-(i+1)=j-1-i by omega] using left (i+1) (by omega))
  · intro i
    exact charge (by omega : 0<j+1) (by simpa only [show j+1+(i+1)=i+(j+2) by omega] using right (i+1))

end LongCycle.Series
