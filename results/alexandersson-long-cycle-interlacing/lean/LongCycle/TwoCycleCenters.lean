import LongCycle.OccupancyRatio
import LongCycle.PowerBrackets
import LongCycle.EndpointPhase

noncomputable section
namespace LongCycle.Series
open Real
open scoped BigOperators

def occupancyFactor (n k u : ℕ) : ℝ := u*occupancy n k u

/-- Neighboring-term crossing in the positive expansion. -/
def occupancyCenter (n k j : ℕ) : ℝ :=
  powerCenter (n-1) j + (Real.log (occupancyFactor n k (j+1)) -
    Real.log (occupancyFactor n k j))

def occupancyWeight (n k u : ℕ) (s : ℝ) : ℝ :=
  powerWeight (n-1) u s * occupancyFactor n k u

theorem occupancyWeight_eq (n k u : ℕ) (hn : 0<n) (s : ℝ) :
    occupancyWeight n k u s = (u:ℝ)^n*Real.exp (-s*u)*occupancy n k u := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [occupancyWeight,powerWeight,occupancyFactor,pow_succ]
  ring

theorem occupancyFactor_bounds {n k u : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k) (hu : 0<u) :
    1 ≤ occupancyFactor n k u ∧ occupancyFactor n k u ≤ 3 := by
  have up : (0:ℝ)<u := by exact_mod_cast hu
  have kp : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
  have hn' : (n:ℝ)≤3*k := by exact_mod_cast h3
  obtain ⟨lo,hi⟩ := occupancy_bounds hk hn hu
  have l := (div_le_iff₀ up).mp lo
  have h := (le_div_iff₀ (mul_pos kp up)).mp (hi.trans (min_le_right _ _))
  change 1 ≤ (u:ℝ)*occupancy n k u ∧ (u:ℝ)*occupancy n k u ≤ 3
  constructor
  · linarith only [l]
  · apply (mul_le_mul_iff_left₀ kp).mp
    nlinarith only [h,hn']

private theorem log_three_bound : Real.log 3 ≤ 11/10 := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mpr
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤11/10) 8
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

private theorem exp_gap_bound : Real.exp (-(231/100:ℝ)) ≤ 1/10 := by
  rw [Real.exp_neg,←one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤231/100) 10
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem occupancyCenter_comparison {n k j : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k) (hj : 0<j) :
    |occupancyCenter n k j-powerCenter (n-1) j| ≤ 11/10 := by
  have bound (u : ℕ) (hu : 0<u) : Real.log (occupancyFactor n k u) ∈ Set.Icc 0 (11/10:ℝ) := by
    obtain ⟨lo,hi⟩ := occupancyFactor_bounds hk hn h3 hu
    exact ⟨Real.log_nonneg lo,(Real.log_le_log (by linarith) hi).trans log_three_bound⟩
  have a := bound j hj
  have b := bound (j+1) (by omega)
  unfold occupancyCenter
  apply abs_le.mpr
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

theorem occupancyWeight_nonneg {n k : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k)
    (u : ℕ) (s : ℝ) : 0 ≤ occupancyWeight n k u s := by
  by_cases hu : u=0
  · simp [hu,occupancyWeight,occupancyFactor]
  · exact mul_nonneg (powerWeight_nonneg _ _ _) (zero_le_one.trans
      (occupancyFactor_bounds hk hn h3 (show 0<u by omega)).1)

theorem occupancyWeight_step {n k u : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k)
    (hu : 0<u) (s : ℝ) : occupancyWeight n k (u+1) s =
      occupancyWeight n k u s*Real.exp (occupancyCenter n k u-s) := by
  have pos (v : ℕ) (hv : 0<v) : 0 < occupancyFactor n k v :=
    zero_lt_one.trans_le (occupancyFactor_bounds hk hn h3 hv).1
  unfold occupancyWeight occupancyCenter
  rw [powerWeight_step _ hu s,show powerCenter (n-1) u+_ - s = (powerCenter (n-1) u-s) +
    (Real.log (occupancyFactor n k (u+1))-Real.log (occupancyFactor n k u)) by ring,
    Real.exp_add,Real.exp_sub (Real.log (occupancyFactor n k (u+1))),Real.exp_log (pos _ (by omega)),Real.exp_log (pos _ hu)]
  field_simp [(pos _ hu).ne']

theorem occupancyWeight_back {n k u : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k)
    (hu : 0<u) (s : ℝ) : occupancyWeight n k u s =
      occupancyWeight n k (u+1) s*Real.exp (s-occupancyCenter n k u) := by
  rw [occupancyWeight_step hk hn h3 hu s,mul_assoc,←Real.exp_add]
  simp

/-- An explicit ceiling-loss allowance for every k≤n≤3k from n=900. -/
theorem occupancy_index_size {n : ℕ} (hn : 900≤n) :
    (491/100:ℝ)*(endpointIndex n (12/5) : ℝ)^2 ≤ ((n-1:ℕ):ℝ) := by
  let r := Real.sqrt n
  let J : ℝ := endpointIndex n (12/5)
  have hn' : (900:ℝ)≤n := by exact_mod_cast hn
  have hr : 30≤r := Real.le_sqrt_of_sq_le (by rw [show (30:ℝ)^2=900 by norm_num]; exact hn')
  have hr2 : r^2=(n:ℝ) := Real.sq_sqrt (by positivity)
  have hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ r/(12/5))
  have Jsmall : J ≤ (9/20)*r := by change ((⌈r/(12/5)⌉₊:ℕ):ℝ) ≤ _; linarith
  have sq := (sq_le_sq₀ (by dsimp [J]; positivity : (0:ℝ)≤J)
    (by dsimp [r]; positivity : 0 ≤ 9/20*r)).mpr Jsmall
  rw [mul_pow,hr2] at sq
  change (491/100:ℝ)*J^2 ≤ _
  rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  nlinarith only [sq,hn']

private theorem occupancy_power_gap {n j u : ℕ} (hu : 0<u) (huj : u≤j)
    (hsize : (491/100:ℝ)*((j:ℝ)+1)^2 ≤ ((n-1:ℕ):ℝ)) :
    491/100 ≤ powerCenter (n-1) u-powerCenter (n-1) (u+1) := by
  have hle : (u:ℝ)+1 ≤ (j:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right huj 1
  have sq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hle
  exact ((le_div_iff₀ (by positivity : (0:ℝ)<((u:ℝ)+1)^2)).mpr
    (by linarith only [sq,hsize])).trans (powerCenter_gap (n-1) hu)

theorem occupancyCenters_separated {n k j : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k)
    (hj : 0<j) (hsize : (491/100:ℝ)*((j:ℝ)+1)^2 ≤ ((n-1:ℕ):ℝ)) :
    271/100 ≤ occupancyCenter n k j-occupancyCenter n k (j+1) := by
  have sep := occupancy_power_gap hj le_rfl hsize
  have h := abs_le.mp (occupancyCenter_comparison hk hn h3 hj)
  have h' := abs_le.mp (occupancyCenter_comparison hk hn h3 (show 0<j+1 by omega))
  linarith only [sep,h.1,h'.2]

theorem occupancyCenter_above {n k j : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k)
    (hj : 0<j) (hsize : (491/100:ℝ)*((j:ℝ)+1)^2 ≤ ((n-1:ℕ):ℝ)) :
    (n:ℝ)/((j:ℝ)+1)+2/5 < occupancyCenter n k j := by
  have jp : (0:ℝ)<j := by exact_mod_cast hj
  have ln := Real.le_log_one_add_of_nonneg (one_div_nonneg.mpr jp.le)
  rw [show 1+1/(j:ℝ)=((j:ℝ)+1)/j by field_simp,
    show 2*(1/(j:ℝ))/(1/j+2)=2/(2*(j:ℝ)+1) by field_simp; ring] at ln
  have pcl : (n:ℝ)/((j:ℝ)+1)+3/2 < powerCenter (n-1) j := by
    calc
      _ < ((n-1:ℕ):ℝ)*(2/(2*(j:ℝ)+1)) := by
        rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one] at hsize ⊢
        have h₁ : 0<(j:ℝ)+1 := by positivity
        have h₂ : 0<2*(j:ℝ)+1 := by positivity
        field_simp
        nlinarith only [hsize,jp,sq_nonneg (j:ℝ)]
      _ ≤ _ := mul_le_mul_of_nonneg_left ln (by positivity)
  have h := abs_le.mp (occupancyCenter_comparison hk hn h3 hj)
  linarith only [pcl,h.1]

theorem occupancy_outer_size {n j : ℕ} (hn : 900≤n) (hj : j<endpointIndex n (12/5)) :
    (491/100:ℝ)*((j:ℝ)+1)^2 ≤ ((n-1:ℕ):ℝ) := by
  have hle : (j:ℝ)+1 ≤ endpointIndex n (12/5) := by exact_mod_cast hj
  exact (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (by positivity) (by positivity)).mpr hle)
    (by norm_num : (0:ℝ)≤491/100)).trans (occupancy_index_size hn)

/-- All brackets have a strict gap above the actual n/J interface. -/
theorem occupancy_outer_above_cutoff {n k j : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k)
    (h900 : 900≤n) (hj : 0<j) (hjJ : j<endpointIndex n (12/5)) :
    endpointCoordinate n (12/5)+2/5 < occupancyCenter n k j := by
  apply lt_of_le_of_lt _ (occupancyCenter_above hk hn h3 hj (occupancy_outer_size h900 hjJ))
  exact add_le_add_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by positivity : (0:ℝ)<(j:ℝ)+1) (by exact_mod_cast hjJ)) _

/-- Complete geometric tails of the actual positive expansion, uniformly
on each crossing bracket throughout k≤n≤3k, n≥900. -/
theorem occupancy_outer_tails {n k j : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k)
    (h900 : 900≤n) (hj : 0<j) (hjJ : j<endpointIndex n (12/5)) {s : ℝ}
    (hs : s ∈ Set.Icc (occupancyCenter n k j-2/5) (occupancyCenter n k j+2/5)) :
    (∀ i<j, occupancyWeight n k (j-1-i) s ≤ occupancyWeight n k j s/10*(1/10:ℝ)^i) ∧
    (∀ i : ℕ, occupancyWeight n k (i+(j+2)) s ≤ occupancyWeight n k (j+1) s/10*(1/10:ℝ)^i) := by
  have size := occupancy_outer_size h900 hjJ
  have cmp (i : ℕ) (hi : 0 < i) : -(11/10:ℝ) ≤ occupancyCenter n k i-powerCenter (n-1) i ∧
      occupancyCenter n k i-powerCenter (n-1) i ≤ 11/10 := abs_le.mp (occupancyCenter_comparison hk hn h3 hi)
  have pos (u : ℕ) : 0 ≤ occupancyWeight n k u s := occupancyWeight_nonneg hk hn h3 u s
  have stepL (u : ℕ) (hu : u<j) : occupancyWeight n k u s ≤ occupancyWeight n k (u+1) s*(1/10) := by
    by_cases z : u=0
    · subst u
      simpa [occupancyWeight,occupancyFactor] using
        (mul_nonneg (pos 1) (by norm_num : (0:ℝ)≤1/10))
    have up : 0<u := by omega
    have gap := occupancy_power_gap up hu.le size
    have mono := powerCenter_antitone (n-1) (by omega : 0<u+1) (show u+1≤j by omega)
    have d : s-occupancyCenter n k u ≤ -(231/100:ℝ) := by
      linarith only [gap,mono,(cmp j hj).2,(cmp u up).1,hs.2]
    rw [occupancyWeight_back hk hn h3 up s]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr d).trans exp_gap_bound) (pos _)
  have stepR (u : ℕ) (hu : j+1≤u) : occupancyWeight n k (u+1) s ≤ occupancyWeight n k u s*(1/10) := by
    have up : 0<u := by omega
    have gap := occupancy_power_gap hj le_rfl size
    have mono := powerCenter_antitone (n-1) (by omega : 0<j+1) hu
    have d : occupancyCenter n k u-s ≤ -(231/100:ℝ) := by
      linarith only [gap,mono,(cmp j hj).1,(cmp u up).2,hs.1]
    rw [occupancyWeight_step hk hn h3 up s]
    exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr d).trans exp_gap_bound) (pos _)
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

theorem occupancyWeight_bracket_balance {n k j : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k)
    (hj : 0<j) {s : ℝ} (hs : s ≤ occupancyCenter n k j+2/5) :
    occupancyWeight n k j s ≤ (5/3)*occupancyWeight n k (j+1) s := by
  have e := (Real.exp_le_exp.mpr (by linarith only [hs] : s-occupancyCenter n k j≤2/5)).trans
    exp_bracket_width.2
  calc
    _ = _ := occupancyWeight_back hk hn h3 hj s
    _ ≤ _ := by rw [mul_comm (5/3:ℝ)]; exact mul_le_mul_of_nonneg_left e (occupancyWeight_nonneg hk hn h3 _ _)

theorem occupancyWeight_bracket_ends {n k j : ℕ} (hk : 2≤k) (hn : k≤n) (h3 : n≤3*k)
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
  · rw [occupancyWeight_step hk hn h3 hj]
    rw [show occupancyCenter n k j-(occupancyCenter n k j+2/5) = -(2/5:ℝ) by ring]
    rw [mul_comm (5/7:ℝ)]
    exact mul_le_mul_of_nonneg_left he (occupancyWeight_nonneg hk hn h3 _ _)
  · rw [occupancyWeight_back hk hn h3 hj]
    rw [show occupancyCenter n k j-2/5-occupancyCenter n k j = -(2/5:ℝ) by ring]
    rw [mul_comm (5/7:ℝ)]
    exact mul_le_mul_of_nonneg_left he (occupancyWeight_nonneg hk hn h3 _ _)

end LongCycle.Series
