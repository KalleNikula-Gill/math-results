import LongCycle.TwoCycleCenters

noncomputable section
namespace LongCycle.Series

/-- The color correction lies between 1 and the degree-to-threshold ratio. -/
theorem occupancyFactor_range {n k u : ℕ} (hk : 2≤k) (hn : k≤n) (hu : 0<u) :
    1≤occupancyFactor n k u ∧ occupancyFactor n k u ≤ (n:ℝ)/k := by
  have up : (0:ℝ)<u := by exact_mod_cast hu
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  obtain ⟨lo,hi⟩ := occupancy_bounds hk hn hu
  have l := (div_le_iff₀ up).mp lo
  have h := (le_div_iff₀ (mul_pos kp up)).mp (hi.trans (min_le_right _ _))
  change 1 ≤ (u:ℝ)*occupancy n k u ∧ (u:ℝ)*occupancy n k u ≤ _
  exact ⟨by linarith only [l],(le_div_iff₀ kp).mpr (by nlinarith only [h])⟩

theorem occupancyWeight_nonneg_all {n k : ℕ} (hk : 2≤k) (hn : k≤n)
    (u : ℕ) (s : ℝ) : 0≤occupancyWeight n k u s := by
  rw [occupancyWeight_eq _ _ _ (by omega) s]
  exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Real.exp_pos _).le) (occupancy_nonnegative hk)

theorem occupancyWeight_step_all {n k u : ℕ} (hk : 2≤k) (hn : k≤n) 
    (hu : 0<u) (s : ℝ) : occupancyWeight n k (u+1) s =
      occupancyWeight n k u s*Real.exp (occupancyCenter n k u-s) := by
  have pos (v : ℕ) (hv : 0<v) : 0 < occupancyFactor n k v :=
    zero_lt_one.trans_le (occupancyFactor_range hk hn hv).1
  unfold occupancyWeight occupancyCenter
  rw [powerWeight_step _ hu s,show powerCenter (n-1) u+_ - s = (powerCenter (n-1) u-s) +
    (Real.log (occupancyFactor n k (u+1))-Real.log (occupancyFactor n k u)) by ring,
    Real.exp_add,Real.exp_sub (Real.log (occupancyFactor n k (u+1))),Real.exp_log (pos _ (by omega)),Real.exp_log (pos _ hu)]
  field_simp [(pos _ hu).ne']

theorem occupancyWeight_back_all {n k u : ℕ} (hk : 2≤k) (hn : k≤n) 
    (hu : 0<u) (s : ℝ) : occupancyWeight n k u s =
      occupancyWeight n k (u+1) s*Real.exp (s-occupancyCenter n k u) := by
  rw [occupancyWeight_step_all hk hn hu s,mul_assoc,←Real.exp_add]
  simp


theorem occupancyWeight_balance_all {n k j : ℕ} (hk : 2≤k) (hn : k≤n) 
    (hj : 0<j) {s : ℝ} (hs : s ≤ occupancyCenter n k j+2/5) :
    occupancyWeight n k j s ≤ (5/3)*occupancyWeight n k (j+1) s := by
  have e := (Real.exp_le_exp.mpr (by linarith only [hs] : s-occupancyCenter n k j≤2/5)).trans
    exp_bracket_width.2
  calc
    _ = _ := occupancyWeight_back_all hk hn hj s
    _ ≤ _ := by rw [mul_comm (5/3:ℝ)]; exact mul_le_mul_of_nonneg_left e (occupancyWeight_nonneg_all hk hn _ _)

theorem occupancyWeight_ends_all {n k j : ℕ} (hk : 2≤k) (hn : k≤n) 
    (hj : 0<j) :
    let lo := occupancyCenter n k j-2/5
    let hi := occupancyCenter n k j+2/5
    occupancyWeight n k (j+1) hi ≤ (5/7)*occupancyWeight n k j hi ∧
    occupancyWeight n k j lo ≤ (5/7)*occupancyWeight n k (j+1) lo := by
  dsimp only
  have he : Real.exp (-(2/5:ℝ)) ≤ 5/7 := by
    rw [Real.exp_neg,←one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith only [exp_bracket_width.1]
  constructor
  · rw [occupancyWeight_step_all hk hn hj]
    rw [show occupancyCenter n k j-(occupancyCenter n k j+2/5) = -(2/5:ℝ) by ring]
    rw [mul_comm (5/7:ℝ)]
    exact mul_le_mul_of_nonneg_left he (occupancyWeight_nonneg_all hk hn _ _)
  · rw [occupancyWeight_back_all hk hn hj]
    rw [show occupancyCenter n k j-2/5-occupancyCenter n k j = -(2/5:ℝ) by ring]
    rw [mul_comm (5/7:ℝ)]
    exact mul_le_mul_of_nonneg_left he (occupancyWeight_nonneg_all hk hn _ _)


/-- All color center displacements are bounded by D when n/k≤exp D. -/
theorem bounded_center_shift {n k : ℕ} (hk : 2≤k) (hn : k≤n) {D : ℝ}
    (ratio : (n:ℝ)/k≤Real.exp D) (j : ℕ) (hj : 0<j) :
    |occupancyCenter n k j-powerCenter (n-1) j| ≤ D := by
  have bound (u : ℕ) (hu : 0<u) : Real.log (occupancyFactor n k u) ∈ Set.Icc 0 D := by
    obtain ⟨lo,hi⟩ := occupancyFactor_range hk hn hu
    exact ⟨Real.log_nonneg lo,(Real.log_le_iff_le_exp (by linarith)).mpr (hi.trans ratio)⟩
  have a := bound j hj
  have b := bound (j+1) (by omega)
  unfold occupancyCenter
  apply abs_le.mpr
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem bounded_power_gap {m j u : ℕ} (hu : 0<u) (huj : u≤j) {D : ℝ} (hD : 0≤D)
    (sz : (2*D+3)*((j:ℝ)+1)^2 ≤ m) : 2*D+3 ≤ powerCenter m u-powerCenter m (u+1) := by
  have hle : (u:ℝ)+1 ≤ (j:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right huj 1
  have sq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hle
  exact ((le_div_iff₀ (by positivity : (0:ℝ)<((u:ℝ)+1)^2)).mpr
    ((mul_le_mul_of_nonneg_left sq (by positivity)).trans sz)).trans (powerCenter_gap m hu)

theorem bounded_centers_separated {n k j : ℕ} {D : ℝ} (hk : 2≤k) (kn : k≤n) (hj : 0<j)
    (hD : 0≤D) (ratio : (n:ℝ)/k≤Real.exp D) (sz : (2*D+3)*((j:ℝ)+1)^2 ≤ ((n-1:ℕ):ℝ)) :
    3≤occupancyCenter n k j - occupancyCenter n k (j+1) := by
  have g := bounded_power_gap hj le_rfl hD sz
  have a := abs_le.mp (bounded_center_shift hk kn ratio j hj)
  have b := abs_le.mp (bounded_center_shift hk kn ratio (j+1) (by omega))
  linarith only [a.1,b.2,g]

theorem pure_center_margin {n j : ℕ} {D : ℝ} (hn : 0<n) (hj : 0<j) (hD : 0≤D)
    (sz : (2*D+3)*((j:ℝ)+1)^2 ≤ ((n-1:ℕ):ℝ)) :
    (n:ℝ)/((j:ℝ)+1)+(D+2/5) < powerCenter (n-1) j := by
  have jp : (0:ℝ)<j := by exact_mod_cast hj
  have ln := Real.le_log_one_add_of_nonneg (one_div_nonneg.mpr jp.le)
  rw [show 1+1/(j:ℝ)=((j:ℝ)+1)/j by field_simp,
    show 2*(1/(j:ℝ))/(1/j+2)=2/(2*(j:ℝ)+1) by field_simp; ring] at ln
  have raw : (n:ℝ)/((j:ℝ)+1)+(D+2/5) < powerCenter (n-1) j := by
    calc
      _ < ((n-1:ℕ):ℝ)*(2/(2*(j:ℝ)+1)) := by
        rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at sz ⊢
        have p : 0<(j:ℝ)+1 := by positivity
        have q : 0<2*(j:ℝ)+1 := by positivity
        field_simp
        nlinarith only [sz,jp,sq_nonneg (j:ℝ),mul_nonneg hD jp.le,hD]
      _ ≤ _ := mul_le_mul_of_nonneg_left ln (Nat.cast_nonneg _)
  exact raw

theorem bounded_center_above {n k j : ℕ} {D : ℝ} (hk : 2≤k) (kn : k≤n) (hj : 0<j)
    (hD : 0≤D) (ratio : (n:ℝ)/k≤Real.exp D) (sz : (2*D+3)*((j:ℝ)+1)^2 ≤ ((n-1:ℕ):ℝ)) :
    (n:ℝ)/((j:ℝ)+1)+2/5 < occupancyCenter n k j := by
  have raw := pure_center_margin (by omega : 0<n) hj hD sz
  have shift := (abs_le.mp (bounded_center_shift hk kn ratio j hj)).1
  linarith

private theorem exp_neg_13_fifths : Real.exp (-(13/5:ℝ)) ≤ 1/10 := by
  rw [Real.exp_neg,←one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤13/5) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

/-- Complete geometric tails from pointwise separation of the neighboring
crossing centers; the two sides may use different separation estimates. -/
theorem occupancy_tails_of_separation {n k j : ℕ} (hk : 2≤k) (kn : k≤n) {s : ℝ}
    (left_sep : ∀ u : ℕ, 0<u → u<j → s-occupancyCenter n k u ≤ -(13/5:ℝ))
    (right_sep : ∀ u : ℕ, j+1≤u → occupancyCenter n k u-s ≤ -(13/5:ℝ)) :
    (∀ i<j, occupancyWeight n k (j-1-i) s ≤ occupancyWeight n k j s/10*(1/10:ℝ)^i) ∧
    (∀ i : ℕ, occupancyWeight n k (i+(j+2)) s ≤ occupancyWeight n k (j+1) s/10*(1/10:ℝ)^i) := by
  have pos (u : ℕ) : 0≤occupancyWeight n k u s := occupancyWeight_nonneg_all hk kn _ _
  have stepL (u : ℕ) (hu : u<j) : occupancyWeight n k u s ≤ occupancyWeight n k (u+1) s*(1/10) := by
    by_cases z : u=0
    · subst u
      simpa [occupancyWeight,occupancyFactor] using (mul_nonneg (pos 1) (by norm_num : (0:ℝ)≤1/10))
    have up : 0<u := by omega
    rw [occupancyWeight_back_all hk kn up s]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (left_sep u up hu)).trans exp_neg_13_fifths) (pos _)
  have stepR (u : ℕ) (hu : j+1≤u) : occupancyWeight n k (u+1) s ≤ occupancyWeight n k u s*(1/10) := by
    rw [occupancyWeight_step_all hk kn (by omega : 0<u) s]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr (right_sep u hu)).trans exp_neg_13_fifths) (pos _)
  have left (i : ℕ) (hi : i≤j) :
      occupancyWeight n k (j-i) s ≤ occupancyWeight n k j s*(1/10:ℝ)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have st := stepL (j-(i+1)) (by omega)
      rw [show j-(i+1)+1=j-i by omega] at st
      exact st.trans (by simpa only [pow_succ,mul_assoc] using
        mul_le_mul_of_nonneg_right (ih (by omega)) (by norm_num : (0:ℝ)≤1/10))
  have right (i : ℕ) : occupancyWeight n k (j+1+i) s ≤ occupancyWeight n k (j+1) s*(1/10:ℝ)^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have tt := mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ)≤1/10)
      exact (stepR (j+1+i) (by omega)).trans (by simpa only [pow_succ,mul_assoc] using tt)
  constructor
  · intro i hi
    have h := left (i+1) (by omega)
    rw [show j-(i+1)=j-1-i by omega,pow_succ] at h
    linarith only [h]
  · intro i
    have h := right (i+1)
    rw [show j+1+(i+1)=i+(j+2) by omega,pow_succ] at h
    linarith only [h]



/-- The entire two-sided tail in a bracket of the actual weights when the raw
power center has enough curvature to absorb the color-factor variation. -/
theorem bounded_center_tails {n k j : ℕ} {D : ℝ} (hk : 2≤k) (kn : k≤n) (hj : 0<j)
    (hD : 0≤D) (ratio : (n:ℝ)/k≤Real.exp D) (sz : (2*D+3)*((j:ℝ)+1)^2 ≤ ((n-1:ℕ):ℝ))
    {s : ℝ} (hs : s ∈ Set.Icc (occupancyCenter n k j-2/5) (occupancyCenter n k j+2/5)) :
    (∀ i<j, occupancyWeight n k (j-1-i) s ≤ occupancyWeight n k j s/10*(1/10:ℝ)^i) ∧
    (∀ i : ℕ, occupancyWeight n k (i+(j+2)) s ≤ occupancyWeight n k (j+1) s/10*(1/10:ℝ)^i) := by
  have cmp (i : ℕ) (hi : 0 < i) : -D ≤ occupancyCenter n k i - powerCenter (n-1) i ∧
      occupancyCenter n k i - powerCenter (n-1) i ≤ D := abs_le.mp (bounded_center_shift hk kn ratio i hi)
  apply occupancy_tails_of_separation hk kn
  · intro u up hu
    have g := bounded_power_gap up hu.le hD sz
    have mono := powerCenter_antitone (n-1) (by omega : 0<u+1) (show u+1≤j by omega)
    linarith only [g,mono,(cmp j hj).2,(cmp u up).1,hs.2]
  · intro u hu
    have g := bounded_power_gap hj le_rfl hD sz
    have mono := powerCenter_antitone (n-1) (by omega : 0<j+1) hu
    linarith only [g,mono,(cmp j hj).1,(cmp u (by omega)).2,hs.1]

end LongCycle.Series
