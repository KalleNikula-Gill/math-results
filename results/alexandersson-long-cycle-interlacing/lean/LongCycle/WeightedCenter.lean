import LongCycle.PowerBrackets
import LongCycle.TwoCycleCenters256

noncomputable section
namespace LongCycle.Series

/-- The center determined by the two actual occupancy-weighted coefficients. -/
private def weightedCenter (n k j : ℕ) : ℝ :=
  powerCenter n j + Real.log (occupancy n k (j+1)/occupancy n k j)

private theorem occ_window {n k u : ℕ} (hk : 2≤k) (hn : k≤n) (window : n≤5*k) (hu : 0<u) :
    1/(u:ℝ) ≤ occupancy n k u ∧ occupancy n k u ≤ 5/(u:ℝ) := by
  have h := occupancy_bounds hk hn hu
  have kp : (0:ℝ)<k := by exact_mod_cast (by omega : 0<k)
  have up : (0:ℝ)<u := by exact_mod_cast hu
  refine ⟨h.1,(h.2.trans (min_le_right _ _)).trans ?_⟩
  rw [div_le_div_iff₀ (mul_pos kp up) up]
  have w : (n:ℝ) ≤ 5*k := by exact_mod_cast window
  nlinarith only [mul_le_mul_of_nonneg_right w up.le]

private theorem log_gap_constant : -(18/5:ℝ)<Real.log (3/100:ℝ) := by
  have growth := pow_le_pow_left₀ (by norm_num : 0≤(1+9/320:ℝ))
    (show (1+9/320:ℝ) ≤ Real.exp (9/320:ℝ) by linarith [Real.add_one_le_exp (9/320:ℝ)]) 128
  rw [←Real.exp_nat_mul] at growth
  norm_num at growth
  apply (Real.lt_log_iff_exp_lt (by norm_num)).2
  rw [Real.exp_neg,inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  linarith

private theorem log_end_constant : -(9/5:ℝ)<Real.log (1/6:ℝ) := by
  have growth := pow_le_pow_left₀ (by norm_num : 0≤(1+9/1280:ℝ))
    (show (1+9/1280:ℝ) ≤ Real.exp (9/1280:ℝ) by linarith [Real.add_one_le_exp (9/1280:ℝ)]) 256
  rw [←Real.exp_nat_mul] at growth
  norm_num at growth
  apply (Real.lt_log_iff_exp_lt (by norm_num)).2
  rw [Real.exp_neg,inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)]
  linarith

/-- Consecutive actual centers have disjoint open radius-2/5 brackets
in the unbounded regime n/k≤5. -/
private theorem weighted_center_gap_of_window {n k j : ℕ} (hk : 2≤k) (hn : k≤n)
    (window : n≤5*k) (hj : 0<j) (size : (881/200:ℝ)*((j:ℝ)+1)^2 ≤ n) :
    (4/5:ℝ) < weightedCenter n k j - weightedCenter n k (j+1) := by
  let a := occupancy n k j
  let b := occupancy n k (j+1)
  let c := occupancy n k (j+1+1)
  have ja : (1:ℝ) ≤ j := by exact_mod_cast hj
  have jp : (0:ℝ) < j := by positivity
  have aB := occ_window hk hn window hj
  have bB := occ_window (u:=j+1) hk hn window (by omega)
  have cB := occ_window (u:=j+1+1) hk hn window (by omega)
  simp only [Nat.cast_succ] at bB cB
  have ap : 0<a := lt_of_lt_of_le (by positivity) aB.1
  have bp : 0<b := lt_of_lt_of_le (by positivity) bB.1
  have cp : 0<c := lt_of_lt_of_le (by positivity) cB.1
  have bound : (3/100:ℝ) ≤ (b/a)/(c/b) := by
    calc
      (3/100:ℝ) ≤ (1/((j:ℝ)+1))^2 / ((5/(j:ℝ))*(5/((j:ℝ)+1+1))) := by
        rw [le_div_iff₀ (by positivity)]
        field_simp
        nlinarith [mul_nonneg (sub_nonneg.mpr ja) (show 0≤(j:ℝ)+3 by positivity)]
      _ ≤ b^2/(a*c) := by
        apply div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) bB.1 2) (mul_pos ap cp)
        exact mul_le_mul aB.2 cB.2 cp.le (by positivity)
      _ = _ := by field_simp
  have ratio := Real.log_le_log (by norm_num : (0:ℝ)<3/100) bound
  rw [Real.log_div (div_pos bp ap).ne' (div_pos cp bp).ne'] at ratio
  have curvature := powerCenter_gap n hj
  have raw : (881/200:ℝ) ≤ (n:ℝ)/((j:ℝ)+1)^2 := (le_div_iff₀ (by positivity)).mpr size
  change 4/5 < (powerCenter n j+Real.log (b/a))-(powerCenter n (j+1)+Real.log (c/b))
  linarith [log_gap_constant]

/-- The last outer bracket stays beyond n/(j+1) when j=J−1 and
the same quadratic size condition holds. -/
private theorem weighted_center_above_cutoff_of_window {n k j : ℕ} (hk : 2≤k) (hn : k≤n)
    (window : n≤5*k) (hj : 5≤j) (size : (881/200:ℝ)*((j:ℝ)+1)^2 ≤ n) :
    (n:ℝ)/((j:ℝ)+1) + 2/5 < weightedCenter n k j := by
  let a := occupancy n k j
  let b := occupancy n k (j+1)
  have jp : (0:ℝ)<j := by exact_mod_cast (by omega : 0<j)
  have five : (5:ℝ)≤j := by exact_mod_cast hj
  have aa := occ_window (u:=j) hk hn window (by omega)
  have bb := occ_window (u:=j+1) hk hn window (by omega)
  simp only [Nat.cast_succ] at bb
  have ap : 0<a := lt_of_lt_of_le (by positivity) aa.1
  have ratio : (1/6:ℝ) ≤ b/a := by
    calc
      (1/6:ℝ) ≤ (1/((j:ℝ)+1))/(5/(j:ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        field_simp
        linarith
      _ ≤ b/a := div_le_div₀ (le_trans (by positivity) bb.1) bb.1 ap aa.2
  have weight := Real.log_le_log (by norm_num : (0:ℝ)<1/6) ratio
  have pure := Real.le_log_one_add_of_nonneg (one_div_nonneg.mpr jp.le)
  rw [show 1+1/(j:ℝ)=((j:ℝ)+1)/j by field_simp] at pure
  rw [show 2*(1/(j:ℝ))/(1/j+2)=2/(2*(j:ℝ)+1) by field_simp; ring] at pure
  have gain : (n:ℝ)/((j:ℝ)+1)+881/400 ≤ (n:ℝ)*(2/(2*(j:ℝ)+1)) := by
    have h₁ : 0<(j:ℝ)+1 := by positivity
    have h₂ : 0<2*(j:ℝ)+1 := by positivity
    field_simp
    nlinarith only [size,jp]
  have pureGain := gain.trans (mul_le_mul_of_nonneg_left pure (Nat.cast_nonneg n))
  change (n:ℝ)/((j:ℝ)+1)+2/5 < (n:ℝ)*Real.log (((j:ℝ)+1)/j) + Real.log (b/a)
  linarith [log_end_constant]

private theorem actual_eq_aux {n k j : ℕ} (hk : 2≤k) (hn : k≤n) (hj : 0<j) :
    occupancyCenter n k j = weightedCenter n k j := by
  have jp : (0:ℝ)<j := by exact_mod_cast hj
  have sp : 0<(j:ℝ)+1 := by positivity
  have ap := lt_of_lt_of_le (by positivity : 0<1/(j:ℝ)) (occupancy_bounds hk hn hj).1
  have bp := lt_of_lt_of_le (by positivity : 0<1/((j+1:ℕ):ℝ))
    (occupancy_bounds (u:=j+1) hk hn (by omega)).1
  simp only [occupancyCenter,weightedCenter,powerCenter,occupancyFactor,Nat.cast_succ,
    Nat.cast_sub (by omega : 1≤n),Real.log_mul sp.ne' bp.ne',
    Real.log_mul jp.ne' ap.ne',Real.log_div sp.ne' jp.ne',Real.log_div bp.ne' ap.ne']
  ring

private theorem quadratic_at_cutoff {n j : ℕ} {c : ℝ} (hn : 256≤n) (hc : 12/5≤c)
    (hj : j<endpointIndex n c) : (881/200:ℝ)*((j:ℝ)+1)^2 ≤ n := by
  have order : endpointIndex n c ≤ endpointIndex n (12/5) := by
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by norm_num) hc
  exact (occupancy_outer_size_256 hn (hj.trans_le order)).trans
    (by exact_mod_cast Nat.sub_le n 1)

/-- The neighboring actual radius-2/5 outer brackets are disjoint throughout
k≤n≤5k and j<J, for all cutoff scales c≥12/5 and n≥256. -/
theorem actual_centers_separated_five {n k j : ℕ} {c : ℝ} (hk : 2≤k) (hn : k≤n)
    (window : n≤5*k) (hm : 256≤n) (hc : 12/5≤c) (hj : 0<j) (hjJ : j<endpointIndex n c) :
    4/5 < occupancyCenter n k j - occupancyCenter n k (j+1) := by
  rw [actual_eq_aux hk hn hj,actual_eq_aux hk hn (by omega : 0<j+1)]
  exact weighted_center_gap_of_window hk hn window hj (quadratic_at_cutoff hm hc hjJ)

/-- At each of the manuscript's cutoff constants, even its last weighted
outer bracket lies wholly above the actual endpoint n/J in this window. -/
theorem actual_last_center_above_five {n k : ℕ} {c : ℝ} (hk : 2≤k) (hn : k≤n)
    (window : n≤5*k) (hm : 256≤n) (hc : 12/5≤c) (hc' : c≤3) :
    endpointCoordinate n c + 2/5 < occupancyCenter n k (endpointIndex n c-1) := by
  let J := endpointIndex n c
  have pc : 0<c := by linarith
  have root : (16:ℝ)≤Real.sqrt n := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr
    (by exact_mod_cast (show 16^2≤n by omega))
  have large : (5:ℝ)<(J:ℝ) := lt_of_lt_of_le ((lt_div_iff₀ pc).2 (by linarith) :
    5<Real.sqrt n/c) (Nat.le_ceil _)
  have hi : 5<J := by exact_mod_cast large
  have size := quadratic_at_cutoff hm hc (j:=J-1) (by change J-1<J; omega)
  have res := weighted_center_above_cutoff_of_window hk hn window (j:=J-1) (by omega) size
  rw [actual_eq_aux hk hn (by change 0<J-1; omega)]
  change (n:ℝ)/(J:ℝ)+2/5 < weightedCenter n k (J-1)
  have eq : ((J-1:ℕ):ℝ)+1=(J:ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤J),Nat.cast_one]
    ring
  simpa only [eq] using res

end LongCycle.Series

#print axioms LongCycle.Series.actual_centers_separated_five
#print axioms LongCycle.Series.actual_last_center_above_five

