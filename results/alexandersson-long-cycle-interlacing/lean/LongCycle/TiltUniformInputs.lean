import LongCycle.IdentifyAmplitudes
import LongCycle.TiltInteraction
import LongCycle.TiltedVariation
import LongCycle.MovingCircle

noncomputable section
namespace LongCycle.Tilt
open Complex Filter
open scoped Topology BigOperators

def tiltParameter (k : ℕ) := Real.exp (1/(2*(k:ℝ)))
def tiltMass (k : ℕ) := (15/2)/(k:ℝ)
def interactionEnvelope (L : ℝ) := (129/200)*(1+Real.log (2+(4/5)*Real.sqrt L))
def budgetEnvelope (k n : ℕ) := tiltMass k*((27/10)*((n:ℝ)/k))*
  Real.exp ((15/2)*interactionEnvelope ((n:ℝ)/k))

theorem tilt_gt_one {k : ℕ} (hk : 1≤k) : 1<tiltParameter k := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  exact Real.one_lt_exp_iff.mpr (by positivity)

theorem tilt_power (k m : ℕ) : tiltParameter k^m = Real.exp ((m:ℝ)/(2*k)) := by
  unfold tiltParameter
  rw [←Real.exp_nat_mul]
  congr 1
  ring

theorem tilt_prefix {k : ℕ} (hk : 3≤k) (N : ℕ) :
    (∑v∈Finset.range (N+1), if k≤v then |cycleDelta k v| *tiltParameter k^v else 0) ≤ tiltMass k := by
  simpa only [tilt_power] using cycle_delta_tilt_cutoff hk N

def retainedSet (k : ℕ) (s : ℝ) : Finset ℤ :=
  interiorPoles s ⟨tiltParameter k*‖pole s 0‖,mul_nonneg (Real.exp_pos _).le (norm_nonneg _)⟩

theorem mem_retainedSet (k : ℕ) (s : ℝ) (i : ℤ) :
    i∈retainedSet k s ↔ 1<‖normalizedPole s i‖*tiltParameter k := by
  rw [retainedSet,mem_interiorPoles,normalizedPole,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_norm,div_mul_eq_mul_div,lt_div_iff₀ (norm_pos_iff.mpr (pole_ne_zero s i)),one_mul]
  exact Iff.of_eq (by congr 1; exact mul_comm ..)

theorem factor_cost {k : ℕ} (hk : 11≤k) {s : ℝ} (hs : 0≤s) (hc : s≤2*(k:ℝ)) (j : ℤ)
    (ne : j≠0) : (2/(k:ℝ))*(‖normalizedPole s j‖^k/‖1-normalizedPole s j/normalizedPole s 0‖)≤129/200 := by
  have rb := interaction_radius hk hs hc
  have eq := interaction_term (show 1≤k by omega) 0 j s
  have g : ‖poleMultiplier s j‖^(k-1)≤1 := pow_le_one₀ (norm_nonneg _) (transition_unit_norm s j)
  have nz : 0 < j.natAbs := Int.natAbs_pos.mpr ne
  have ja : (1:ℝ)≤((j-0).natAbs:ℝ) := by simpa only [sub_zero] using (show (1:ℝ)≤(j.natAbs:ℝ) by exact_mod_cast nz)
  have jq : ‖poleMultiplier s j‖^(k-1)/((j-0).natAbs:ℝ)≤1 :=
    (div_le_one (zero_lt_one.trans_le ja)).2 (g.trans ja)
  change (2/(k:ℝ))*(‖poleMultiplier s j‖^k/‖1-poleMultiplier s j/poleMultiplier s 0‖) ≤ _
  rw [eq]
  calc
    _ ≤ (2/(k:ℝ))*(‖pole s 0‖/(2*Real.pi)*1) := by gcongr
    _ = ‖pole s 0‖/(Real.pi*k) := by ring
    _ ≤ _ := rb

private theorem odd_lower (i : ℤ) : 1 ≤ |1-2*(i:ℝ)| := by
  have z : (1:ℤ)≤|1-2*i| := by
    by_cases h : 0 < i
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  exact_mod_cast z

theorem budget_bound {k n : ℕ} (hk : 11≤k) (hl : 64*k≤n) {s : ℝ} (hs : 0≤s)
    (ht : s≤3*Real.sqrt n) (hc : s≤2*(k:ℝ)) (S : Finset ℤ) (c : ℂ) (a : ℝ) (ap : 0≤a)
    (ang : ∀ i, ‖normalizedPole s i-c‖≤|1-2*(i:ℝ)| *a) :
    tiltBudget k s (tiltMass k) S c ≤ budgetEnvelope k n * a := by
  let L := (n:ℝ)/k
  let U := interactionEnvelope L
  let w := normalizedPole s
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have vp : 0≤tiltMass k := by dsimp [tiltMass]; positivity
  have ex (i : ℤ) :
      tiltMass k*(∑j∈S.erase i,‖w j‖^k/‖1-w j/w i‖)≤(15/2)*U := by
    rw [show tiltMass k*(∑j∈S.erase i,‖w j‖^k/‖1-w j/w i‖)=(15/2)*poleInteraction k S w i by
      unfold tiltMass poleInteraction; ring]
    exact mul_le_mul_of_nonneg_left (interaction_large_ratio hk hl hs ht hc S i) (by norm_num)
  let e := Real.exp ((15/2)*U)
  have ep : 0≤e := (Real.exp_pos _).le
  have term (i : ℤ) : ‖w i‖^(k-1)*‖w i-c‖*Real.exp (tiltMass k*(∑j∈S.erase i,‖w j‖^k/‖1-w j/w i‖)) ≤
      (|1-2*(i:ℝ)| *‖w i‖^(k-1))*(e*a) := by
    calc
      _ ≤ (‖w i‖^(k-1)*(|1-2*(i:ℝ)| *a))*e := by
        gcongr
        · exact ang i
        · exact Real.exp_le_exp.mpr (ex i)
      _ = _ := by ring
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i (_ : i∈S) => term i)) vp)
  rw [←Finset.sum_mul]
  have lb := lattice_first_large_ratio hk hl hs ht S
  calc
    _ ≤ tiltMass k*(((27/10)*L)*(e*a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right lb (mul_nonneg ep ap)) vp
    _ = _ := by unfold budgetEnvelope; dsimp only [L,U,e]; ring

theorem budget_zero {k n : ℕ} (hk : 11≤k) (hl : 64*k≤n) {s : ℝ} (hs : 0≤s)
    (ht : s≤3*Real.sqrt n) (hc : s≤2*(k:ℝ)) (S : Finset ℤ) :
    tiltBudget k s (tiltMass k) S 0 ≤ budgetEnvelope k n := by
  simpa only [mul_one] using budget_bound hk hl hs ht hc S 0 1 (by norm_num) (fun i => by
    rw [sub_zero,mul_one]
    exact (transition_unit_norm s i).trans (odd_lower i))

theorem budget_difference {k n : ℕ} (hk : 11≤k) (hl : 64*k≤n) {s : ℝ} (hs : 0≤s)
    (ht : s≤3*Real.sqrt n) (hc : s≤2*(k:ℝ)) (S : Finset ℤ) :
    tiltBudget k s (tiltMass k) S (Real.cos (principalAngle s):ℂ) ≤
      budgetEnvelope k n * Real.sin (principalAngle s) :=
  budget_bound hk hl hs ht hc S _ _ (sin_principalAngle_pos s).le (poleMultiplier_angle_bound hs)

theorem polePowerSum_bound {k n : ℕ} (hk : 11≤k) (hl : 64*k≤n) {s : ℝ} (hs : 0≤s)
    (ht : s≤3*Real.sqrt n) :
    ‖polePowerSum s n‖≤(27/10)*((n:ℝ)/k) := by
  have lim := (polePowerSum_hasSum s (show 2≤n by omega)).norm
  apply le_of_tendsto lim
  filter_upwards with S
  calc
    _ ≤ ∑ j∈S,‖normalizedPole s j^n‖ := norm_sum_le _ _
    _ ≤ ∑ j∈S,|1-2*(j:ℝ)| *‖poleMultiplier s j‖^(k-1) := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_pow]
      apply (pow_le_pow_of_le_one (norm_nonneg _) (transition_unit_norm s j) (show k-1≤n by omega)).trans
      exact le_mul_of_one_le_left (by positivity) (odd_lower j)
    _ ≤ _ := lattice_first_large_ratio hk hl hs ht S

/-- Summing the difference recurrence over at most a k-window gives the extra
factor 1/(n+1) in the singleton correction. -/
theorem large_delta_bound {k n : ℕ} (hk : 11≤k) (hl : 64*k≤n) :
    (n:ℝ)*(k:ℝ)*|cycleDelta k (n+1)| ≤ 1/((⌊(n:ℝ)/k⌋₊-1).factorial:ℝ) := by
  let p := ⌊(n:ℝ)/k⌋₊-1
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have div : (64:ℝ)≤(n:ℝ)/k := (le_div_iff₀ kp).2 (by exact_mod_cast hl)
  have low : 64≤⌊(n:ℝ)/k⌋₊ := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast div)
  have pp : 2≤p := by dsimp [p]; omega
  have id : p+1=⌊(n:ℝ)/k⌋₊ := by dsimp [p]; omega
  have prod : (p+1)*k≤n := by
    exact_mod_cast (le_div_iff₀ kp).mp (id ▸ Nat.floor_le (show 0≤(n:ℝ)/k by positivity))
  let d := n+1-k+1-p*k
  have start : p*k≤n+1-k+1 := by rw [Nat.add_mul,one_mul] at prod; omega
  have rel := congrArg abs (cycleDelta_recurrence (show 3≤k by omega) (show 2*k≤n+1 by omega))
  simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (n+1) : (0:ℝ)≤(n+1:ℕ)),abs_neg] at rel
  have sum := Finset.abs_sum_le_sum_abs (fun j => cycleDelta k (n+1-k+1+j)) (Finset.range (k-1))
  have win := variation_subinterval k (p*k) d (k-1) (d+(k-1)) (le_refl _)
  have eq : p*k+d=n+1-k+1 := by dsimp [d]; omega
  rw [eq] at win
  have ds := (mul_le_mul_of_nonneg_left win kp.le).trans
    (variation_factorial_finite (show 3≤k by omega) p pp (d+(k-1)))
  change (k:ℝ)*(∑ j∈Finset.range (k-1),|cycleDelta k (n+1-k+1+j)|)≤_ at ds
  have lim := mul_le_mul_of_nonneg_left (rel.le.trans sum) kp.le
  push_cast at lim
  change _≤1/(p.factorial:ℝ)
  nlinarith only [lim,ds,mul_nonneg kp.le (abs_nonneg (cycleDelta k (n+1)))]
end LongCycle.Tilt
