import LongCycle.CutoffMass
import LongCycle.TwoCycleErrors
import LongCycle.PhaseAssembly

noncomputable section
namespace LongCycle

open Complex Filter
open scoped BigOperators Topology

private def oddAbs (i : ℤ) : ℝ := |1-2*(i:ℝ)|

private theorem oddAbs_one_le (i : ℤ) : 1≤oddAbs i := by
  have h : (1:ℤ)≤|1-2*i| := by
    rcases le_or_gt i 0 with h|h
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_nonpos (by omega)]; omega
  unfold oddAbs
  exact_mod_cast h

private theorem degree_profile {k : ℕ} (hk : 129≤k) {s : ℝ}
    (hr : ‖pole s 0‖^2 ≤ 112*(k:ℝ)*Real.pi^2) (i : ℕ) (hi : 0 < i) :
    ‖poleMultiplier s ((i:ℤ)+1)‖^(k-1) ≤ (128/(i:ℝ)^2)^2 := by
  let R := ‖pole s 0‖
  let P := ‖pole s ((i:ℤ)+1)‖
  let x := (4*Real.pi^2*(i:ℝ)*(i+1))/R^2
  let l := (k-1)/4
  have rp : 0 < R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have pp : 0 < P := norm_pos_iff.mpr (pole_ne_zero s ((i:ℤ)+1))
  have ip : 0 < (i:ℝ) := by exact_mod_cast hi
  have rat₀ : 0 ≤ R/P := div_nonneg rp.le pp.le
  have rat₁ : R/P ≤ 1 := (div_le_one pp).2 (nearest_pole s _)
  have lk : 7*k≤32*l := by dsimp [l]; omega
  have lr : 7*(k:ℝ)≤32*(l:ℝ) := by exact_mod_cast lk
  have hbase : R^2 ≤ 512*(l:ℝ)*Real.pi^2 := by
    exact hr.trans (mul_le_mul_of_nonneg_right (by linarith only [lr]) (sq_nonneg _))
  have xp : 0≤x := by dsimp [x]; positivity
  have diff : (P/R)^2=1+x := by
    have t := pole_norm_sq s ((i:ℤ)+1)
    push_cast at t
    have t' := radius_sq s
    change P^2 = _ at t
    change R^2 = _ at t'
    rw [div_pow]
    dsimp only [x]
    field_simp
    nlinarith only [t,t']
  have main : (i:ℝ)^2/128 ≤ (1+x)^l := by
    apply le_trans _ (one_add_mul_le_pow (by linarith only [xp]) l)
    dsimp only [x]
    rw [←mul_div_assoc,←sub_le_iff_le_add',le_div_iff₀ (sq_pos_of_pos rp)]
    have m := mul_le_mul_of_nonneg_right hbase (sq_nonneg (i:ℝ))
    have p : 0≤(i:ℝ)*l*Real.pi^2 := by positivity
    nlinarith only [m,p,sq_nonneg R]
  have invb : (R/P)^(2*l) ≤ 128/(i:ℝ)^2 := by
    have h : (i:ℝ)^2/128 ≤ (P/R)^(2*l) := by simpa only [pow_mul,diff] using main
    have invh := one_div_le_one_div_of_le (by positivity : 0<(i:ℝ)^2/128) h
    simpa only [one_div,←inv_pow,inv_div] using invh
  have exp : 2*l*2 ≤ k-1 := by dsimp [l]; omega
  change ‖(‖pole s 0‖:ℂ)/pole s ((i:ℤ)+1)‖^(k-1) ≤ _
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  change (R/P)^(k-1) ≤ _
  calc
    _ ≤ (R/P)^(2*l*2) := pow_le_pow_of_le_one rat₀ rat₁ exp
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) invb 2

private theorem weight_finite_bound {k : ℕ} (hk : 129≤k) {s : ℝ}
    (hr : ‖pole s 0‖^2 ≤ 112*(k:ℝ)*Real.pi^2) (S : Finset ℤ) :
    ∑ i ∈ S, oddAbs i*‖poleMultiplier s i‖^(k-1) ≤ 200002 := by
  let b := fun i => oddAbs i*‖poleMultiplier s i‖^(k-1)
  have pos (i : ℤ) : 0≤b i := by dsimp [b,oddAbs]; positivity
  have bi (i : ℕ) (hi : 0 < i) :
      (2*(i:ℝ)+1)*‖poleMultiplier s ((i:ℤ)+1)‖^(k-1) ≤ 50000/(i:ℝ)^2 := by
    have ip : 0<(i:ℝ) := by exact_mod_cast hi
    have one : (1:ℝ)≤ i := by exact_mod_cast (show 1≤ i by omega)
    apply (mul_le_mul_of_nonneg_left (degree_profile hk hr i hi) (by positivity : (0:ℝ)≤2*i+1)).trans
    field_simp
    have z := mul_le_mul_of_nonneg_right (show 1≤(i:ℝ)^2 by nlinarith only [sq_nonneg ((i:ℝ)-1),one]) (sq_nonneg (i:ℝ))
    nlinarith only [z,sq_nonneg ((i:ℝ)-1),one,sq_nonneg (i:ℝ)]
  have eqp (i : ℕ) : oddAbs ((i:ℤ)+1) = 2*(i:ℝ)+1 := by
    simp only [oddAbs,Int.cast_add,Int.cast_natCast,Int.cast_one]
    rw [abs_of_nonpos (by linarith [show (0:ℝ)≤ i from Nat.cast_nonneg i])]; ring
  have eqm (i : ℕ) : oddAbs (-(i:ℤ)) = 2*(i:ℝ)+1 := by simp [oddAbs,abs_of_nonneg (by positivity : 0≤1+2*(i:ℝ))]; ring
  have bounds (i : ℕ) (hi : 0 < i) :
      ‖(b ((i:ℤ)+1):ℂ)‖ ≤ 50000/(i:ℝ)^2 ∧ ‖(b (-(i:ℤ)):ℂ)‖ ≤ 50000/(i:ℝ)^2 := by
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos _)]
    simp only [b,eqp,eqm]
    have sym : ‖poleMultiplier s ((i:ℤ)+1)‖=‖poleMultiplier s (-(i:ℤ))‖ := by
      simp [poleMultiplier,pole_norm_symm]
    rw [←sym]
    exact ⟨bi i hi,bi i hi⟩
  obtain ⟨sm,h⟩ := norm_secondary_tsum_le (F:=fun i => (b i:ℂ)) (C:=50000) (by norm_num) bounds
  have sm' := Complex.summable_ofReal.mp sm
  have b0 : b 0 = 1 := by simp [b,oddAbs,poleMultiplier,(norm_ne_zero_iff.mpr (pole_ne_zero s 0))]
  have b1 : b 1 = 1 := by
    have eq : ‖pole s 1‖=‖pole s 0‖ := by simpa using pole_norm_symm s 0
    norm_num [b,oddAbs,poleMultiplier,eq,(norm_ne_zero_iff.mpr (pole_ne_zero s 0))]
  rw [←Complex.ofReal_tsum,b0,b1] at h
  have hm : |(∑' d, b d)-2| ≤ 4*50000 := by
    have h' : ‖(((∑' d, b d)-2:ℝ):ℂ)‖ ≤ 4*50000 := by
      push_cast
      norm_num at h ⊢
      rwa [←Complex.ofReal_tsum]
    simpa only [Complex.norm_real,Real.norm_eq_abs] using h'
  have global : ∑' d, b d ≤ 200002 := by linarith [(abs_le.mp hm).2]
  exact (sm'.sum_le_tsum S (fun i _ => pos i)).trans global

private theorem pole_separation {i j : ℤ} (ne : j≠i) (s : ℝ) :
    Real.pi ≤ ‖pole s j - pole s i‖ := by
  have d : 1 ≤ |i-j| := by
    rcases le_or_gt i j with h|h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  have dr : 1 ≤ |(i:ℝ)-(j:ℝ)| := by exact_mod_cast d
  have e : pole s j-pole s i =
      ((2*((i:ℝ)-(j:ℝ))*Real.pi:ℝ):ℂ)*Complex.I := by
    push_cast
    unfold pole
    ring
  rw [e,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_mul,
    abs_of_pos Real.pi_pos]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_right dr Real.pi_pos.le,Real.pi_pos]

private theorem interaction_term {k : ℕ} (hk : 1≤k) {i j : ℤ} (ne : j≠i) (s : ℝ) :
    ‖poleMultiplier s j‖^k/‖1-poleMultiplier s j/poleMultiplier s i‖ ≤
      (‖pole s 0‖/Real.pi) * ‖poleMultiplier s j‖^(k-1) := by
  let R := ‖pole s 0‖
  have rc : (R:ℂ)≠0 := by exact_mod_cast (norm_ne_zero_iff.mpr (pole_ne_zero s 0))
  have pj := pole_ne_zero s j
  have pi := pole_ne_zero s i
  have eq : 1-poleMultiplier s j/poleMultiplier s i =
      (pole s j-pole s i)/pole s j := by
    change 1-(R/pole s j)/(R/pole s i) = _
    field_simp [pi,pj,rc]
  rw [eq,norm_div]
  have gap := pole_separation ne s
  have np := Real.pi_pos.trans_le gap
  have pw : ‖poleMultiplier s j‖^k=‖poleMultiplier s j‖^(k-1)*‖poleMultiplier s j‖ := by
    conv_lhs => rw [show k=k-1+1 by omega,pow_succ]
  have re : ‖poleMultiplier s j‖=R/‖pole s j‖ := by simp [poleMultiplier,R]
  rw [pw,re]
  calc
    _ = (R/‖pole s j-pole s i‖) * (R/‖pole s j‖)^(k-1) := by
      field_simp [norm_ne_zero_iff.mpr pj,np.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (norm_nonneg _) Real.pi_pos gap) (by positivity)

private theorem double_radius {n : ℕ} (hn : 256≤n) {s : ℝ} (hs : 0≤s) (ht : s≤4*Real.sqrt n) :
    ‖pole s 0‖/Real.pi ≤ Real.sqrt ((2*n:ℕ):ℝ) := by
  apply radius_ratio_bound (by omega) hs
  apply ht.trans
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n),Real.sq_sqrt (Nat.cast_nonneg _)]
  push_cast
  nlinarith only [(Nat.cast_nonneg n : (0:ℝ)≤n)]

private theorem sector_radius {n k : ℕ} (hk : 10^32 ≤ k) (hl : k≤n) (hn : n≤64*k)
    {s : ℝ} (hs : 0≤s) (ht : s≤4*Real.sqrt n) :
    ‖pole s 0‖^2≤112*(k:ℝ)*Real.pi^2 ∧ ‖pole s 0‖/Real.pi ≤ 2*(k:ℝ)/10^15 := by
  have kt : (10:ℝ)^32 ≤ (k:ℝ) := by exact_mod_cast hk
  have nl : (n:ℝ)≤64*(k:ℝ) := by exact_mod_cast hn
  have rr := double_radius (n:=n) (by norm_num at hk; omega) hs ht
  have pi2 : (19/2:ℝ)≤Real.pi^2 := by nlinarith only [Real.pi_gt_d2,sq_nonneg (Real.pi-3.14)]
  have sq := (sq_le_sq₀ hs (by positivity)).2 ht
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at sq
  constructor
  · rw [radius_sq]
    have m := mul_le_mul_of_nonneg_right pi2 (show 0≤112*(k:ℝ)-1 by linarith only [kt])
    nlinarith only [sq,m,nl,kt]
  · apply rr.trans
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    have big := mul_le_mul_of_nonneg_right kt (Nat.cast_nonneg k)
    nlinarith only [nl,big,(Nat.cast_nonneg k : (0:ℝ)≤k)]

private theorem finite_cost {k : ℕ} (hk : 129≤k) {s : ℝ}
    (hr : ‖pole s 0‖^2 ≤ 112*(k:ℝ)*Real.pi^2)
    (small : ‖pole s 0‖/Real.pi ≤ 2*(k:ℝ)/10^15)
    (S : Finset ℤ) (i : ℤ) : Real.exp (2*poleInteraction k S (poleMultiplier s) i)-1 ≤ 1/10^8 := by
  let w := poleMultiplier s
  have kpos : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have pos (j : ℤ) : 0≤‖w j‖^k / ‖1-w j/w i‖ := by positivity
  have up : ∑ j ∈ S.erase i, ‖w j‖^k / ‖1-w j/w i‖ ≤
      (‖pole s 0‖/Real.pi)*(200002:ℝ) := by
    calc
      _ ≤ ∑ j ∈ S.erase i, (‖pole s 0‖/Real.pi)*(oddAbs j * ‖w j‖^(k-1)) := by
        apply Finset.sum_le_sum
        intro j hj
        apply (interaction_term (show 1≤k by omega) (Finset.mem_erase.mp hj).1 s).trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_mul_of_one_le_left (by positivity) (oddAbs_one_le j)
      _ ≤ _ := by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (weight_finite_bound hk hr _) (by positivity)
  have u : poleInteraction k S w i ≤ 1/10^9 := by
    unfold poleInteraction
    apply (div_le_iff₀ kpos).2
    apply up.trans
    linarith only [small,kpos]
  have e := Real.exp_le_exp.mpr (show 2*poleInteraction k S w i ≤ 2/10^9 by linarith only [u])
  have num := Real.exp_bound_div_one_sub_of_interval (x:=(2:ℝ)/10^9) (by norm_num) (by norm_num)
  apply sub_le_iff_le_add.mpr
  exact (e.trans num).trans (by norm_num)

private theorem huge_remainder {n k : ℕ} (hk : 10^32≤k) (hl : k≤n) (hn : n≤64*k)
    {s : ℝ} (hs : 0≤s) (ht : s≤4*Real.sqrt n) {m : ℕ} (hm : 2≤m) (c : ℂ) {y : ℝ}
    (hy : 0≤y) (hc : ∀ i : ℤ, ‖poleMultiplier s i-c‖ ≤ oddAbs i*y) :
    ‖singletonRemainder k (m+1) s - c*singletonRemainder k m s‖ ≤ (1/100)/(k:ℝ)*y := by
  let w := poleMultiplier s
  have h129 : 129≤k := by norm_num at hk; omega
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have ⟨hr,small⟩ := sector_radius hk hl hn hs ht
  apply singletonRemainder_difference_le (by omega) hs hm
  intro S
  change (2/(k:ℝ))*∑ i ∈ S, ‖w i‖^(k-1)*‖w i-c‖*(Real.exp (2*poleInteraction k S w i)-1) ≤ _
  have rows (i : ℤ) : ‖w i‖^(k-1)*‖w i-c‖ * (Real.exp (2*poleInteraction k S w i)-1) ≤
      (oddAbs i*‖w i‖^(k-1))*(y/10^8) := by
    apply (mul_le_mul_of_nonneg_left (finite_cost h129 hr small S i) (by positivity : 0≤‖w i‖^(k-1)*‖w i-c‖)).trans
    have up := mul_le_mul_of_nonneg_left (hc i) (pow_nonneg (norm_nonneg (w i)) (k-1))
    apply (mul_le_mul_of_nonneg_right up (by norm_num : (0:ℝ)≤1/10^8)).trans_eq
    ring
  have maj := Finset.sum_le_sum (s:=S) (fun i _ => rows i)
  rw [←Finset.sum_mul] at maj
  have wt := weight_finite_bound h129 hr S
  apply (mul_le_mul_of_nonneg_left (maj.trans (mul_le_mul_of_nonneg_right wt (by positivity)))
    (by positivity : 0≤2/(k:ℝ))).trans
  field_simp
  linarith only [hy]

private theorem singleton_power_bounds {n : ℕ} (hn : 129≤n) {s : ℝ} (hs : 0≤s)
    (ht : s≤4*Real.sqrt n) :
    PowerSumErrors s n (6/25) (37/50) ∧ ‖polePowerSum s (n+1)‖ ≤ 3 := by
  have scale : s≤12/5*Real.sqrt ((3*n-2:ℕ):ℝ) := by
    apply ht.trans
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n),Real.sq_sqrt (Nat.cast_nonneg _)]
    rw [Nat.cast_sub (by omega)]
    push_cast
    have bound : (129:ℝ)≤n := by exact_mod_cast hn
    linarith only [bound]
  have all := (two_cycle_power_errors (k:=n) (n:=3*n-2) (by omega) (by omega) hs scale).1
  refine ⟨all n (le_refl _),?_⟩
  let a : ℝ := 2*Real.cos (((n+1:ℕ):ℝ)*principalAngle s)
  have close : ‖polePowerSum s (n+1)-(a:ℂ)‖≤6/25 := (all (n+1) (by omega)).1
  have na : ‖(a:ℂ)‖≤2 := by
    simp only [a,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [abs_le.mpr ⟨Real.neg_one_le_cos (((n+1:ℕ):ℝ)*principalAngle s),
        Real.cos_le_one (((n+1:ℕ):ℝ)*principalAngle s)⟩]
  exact (norm_le_norm_sub_add _ (a:ℂ)).trans (by linarith only [close,na])

private theorem probability_delta_bound {k n : ℕ} (hk : 3≤k) (hn : 2*k≤n+1) :
    (k:ℝ)*|cycleProbability k (n+1)-cycleProbability k n| ≤ 1/((n:ℝ)+1) := by
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have pl : 0≤1/(2*(k:ℝ)-1) := by
    apply one_div_nonneg.mpr
    have : 3≤(k:ℝ) := by exact_mod_cast hk
    linarith
  have a := probability_bounds (n:=n) hk (by omega)
  have b := probability_bounds (n:=n+1-k) hk (by omega)
  have diff : |cycleProbability k (n+1-k)-cycleProbability k n| ≤ 1/(k:ℝ) :=
    abs_le.mpr ⟨by linarith [b.1,a.2],by linarith [a.1,b.2]⟩
  have id : ((n:ℝ)+1)*(cycleProbability k (n+1)-cycleProbability k n) =
      cycleProbability k (n+1-k)-cycleProbability k n := by
    linear_combination probability_recurrence k n hk (by omega)
  rw [←id,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤n+1)] at diff
  apply (le_div_iff₀ (by positivity : (0:ℝ)<n+1)).2
  nlinarith only [(le_div_iff₀ kp).mp diff]

private theorem sin_large {n : ℕ} (hn : 10^32≤n) {s : ℝ} (hs : 0≤s)
    (ht : s≤4*Real.sqrt n) : 3/((n:ℝ)+1) ≤ Real.sin (principalAngle s)/100 := by
  have N : (10:ℝ)^32 ≤ (n:ℝ) := by exact_mod_cast hn
  have rr := double_radius (n:=n) (by norm_num at hn; omega) hs ht
  have root : Real.sqrt ((2*n:ℕ):ℝ) ≤ ((n:ℝ)+1)/300 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right N (Nat.cast_nonneg n),(sq_nonneg (n:ℝ))]
  have bound := rr.trans root
  rw [div_le_div_iff₀ Real.pi_pos (by norm_num)] at bound
  have rp := norm_pos_iff.mpr (pole_ne_zero s 0)
  have y : Real.sin (principalAngle s) = Real.pi/‖pole s 0‖ := by
    rw [principalAngle_arg hs,Complex.sin_arg]; simp [pole]
  rw [y,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [bound]

/-- A completely uniform middle sign comparison over variable restrictions
of sufficiently large size and all ratios between two and sixty-four.
The conservative threshold permits coarse rational bounds on pole sums. -/
theorem singleton_sector_phase {n k : ℕ} (hk : 10^32≤k) (hl : 2*k≤n) (hn : n≤64*k)
    {s : ℝ} (hs : 0≤s) (ht : s≤4*Real.sqrt n) :
    PhaseBoundsAt n k s ((n:ℝ)*principalAngle s) := by
  let a := cycleProbability k
  let z := fun m => angularValue m k s
  let q := fun m => (polePowerSum s m).re
  let θ := principalAngle s
  let c := Real.cos θ
  let y := Real.sin θ
  let φ := (n:ℝ)*θ
  have h129 : 129≤k := by norm_num at hk; omega
  have h3 : 3≤k := by omega
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have yp : 0<y := sin_principalAngle_pos s
  have k3 : (3:ℝ)≤k := by exact_mod_cast h3
  have denom : 0<2*(k:ℝ)-1 := by linarith
  have lower := (probability_bounds h3 (show k≤n by omega)).1
  change 1/(2*(k:ℝ)-1)≤a n at lower
  have ap : 0<a n := (one_div_pos.mpr denom).trans_le lower
  have minA : 1/(k:ℝ) ≤ 2*a n := by
    apply (div_le_iff₀ kp).2
    nlinarith only [(div_le_iff₀ denom).mp lower,ap]
  have small : (1/100)/(k:ℝ) ≤ a n/50 := by
    convert mul_le_mul_of_nonneg_left minA (by norm_num : (0:ℝ)≤1/100) using 1 <;> ring
  have rem (m : ℕ) : (singletonRemainder k m s).re=z m-a m*q m := by
    simp [singletonRemainder,a,z,q,Complex.mul_re]
  have rawV := huge_remainder hk (by omega) hn hs ht (m:=n-1) (by omega)
    0 (y:=1) (by norm_num) (fun i => by
      rw [sub_zero,mul_one]
      exact (transition_unit_norm s i).trans (oddAbs_one_le i))
  rw [show n-1+1=n by omega,zero_mul,sub_zero,mul_one] at rawV
  have v : |z n-a n*q n| ≤ (1/100)/(k:ℝ) := by
    rw [←rem]
    exact (Complex.abs_re_le_norm _).trans rawV
  have rawW := huge_remainder hk (by omega) hn hs ht (m:=n) (by omega)
    (c:ℂ) yp.le (poleMultiplier_angle_bound hs)
  have w : |(z (n+1)-a (n+1)*q (n+1))-c*(z n-a n*q n)| ≤ (1/100)/(k:ℝ)*y := by
    simpa only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
      sub_zero,rem] using (Complex.abs_re_le_norm _).trans rawW
  obtain ⟨⟨pV,pW⟩,pN⟩ := singleton_power_bounds (show 129≤n by omega) hs ht
  have pv : |q n-2*Real.cos φ| ≤ 6/25 := by
    simpa only [q,φ,θ,Complex.sub_re,Complex.ofReal_re] using (Complex.abs_re_le_norm _).trans pV
  have pw : |(q (n+1)-c*q n)/y+2*Real.sin φ| ≤ 37/50 := by
    simpa only [q,φ,θ,c,y,Complex.sub_re,Complex.add_re,Complex.div_ofReal_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
      (Complex.abs_re_le_norm _).trans pW
  have pw' : |q (n+1)-c*q n+2*y*Real.sin φ| ≤ 37/50*y := by
    have id : q (n+1)-c*q n+2*y*Real.sin φ=((q (n+1)-c*q n)/y+2*Real.sin φ)*y := by
      field_simp [yp.ne']
    rw [id,abs_mul,abs_of_pos yp]
    exact mul_le_mul_of_nonneg_right pw yp.le
  have qN : |q (n+1)|≤3 := (Complex.abs_re_le_norm _).trans pN
  have delta := probability_delta_bound h3 (show 2*k≤n+1 by omega)
  change (k:ℝ)*|a (n+1)-a n| ≤ 1/((n:ℝ)+1) at delta
  have deltaTerm : |(a (n+1)-a n)*q (n+1)| ≤ (1/100)/(k:ℝ)*y := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left qN (abs_nonneg _)).trans
    have tiny := sin_large (n:=n) (by omega) hs ht
    apply (mul_le_mul_iff_right₀ kp).mp
    calc
      _ ≤ 3/((n:ℝ)+1) := by convert mul_le_mul_of_nonneg_right delta (by norm_num : (0:ℝ)≤3) using 1 <;> ring
      _ ≤ y/100 := tiny
      _ = _ := by field_simp
  have Apos := mul_pos (by norm_num : (0:ℝ)<2) ap
  have val : |z n-(2*a n)*Real.cos φ| ≤ (2*a n)/4 := by
    calc
      _ = |(z n-a n*q n)+a n*(q n-2*Real.cos φ)| := by congr 1; ring
      _ ≤ |z n-a n*q n|+a n*|q n-2*Real.cos φ| := by
        simpa only [abs_mul,abs_of_pos ap] using abs_add_le (z n-a n*q n) (a n*(q n-2*Real.cos φ))
      _ ≤ _ := by
        have h := add_le_add v (mul_le_mul_of_nonneg_left pv ap.le)
        nlinarith only [h,small,ap]
  have dif : |z (n+1)-c*z n+(2*a n)*y*Real.sin φ| ≤ (2*a n*y)/2 := by
    let X := (z (n+1)-a (n+1)*q (n+1))-c*(z n-a n*q n)
    let Y := (a (n+1)-a n)*q (n+1)
    let Z := a n*(q (n+1)-c*q n+2*y*Real.sin φ)
    have hz : |Z| ≤ a n*(37/50*y) := by
      dsimp only [Z]
      rw [abs_mul,abs_of_pos ap]
      exact mul_le_mul_of_nonneg_left pw' ap.le
    have sum := (abs_add_le (X+Y) Z).trans (add_le_add_right (abs_add_le X Y) _)
    have total := sum.trans (add_le_add (add_le_add w deltaTerm) hz)
    have eq : z (n+1)-c*z n+(2*a n)*y*Real.sin φ=X+Y+Z := by dsimp only [X,Y,Z]; ring
    rw [eq]
    apply total.trans
    nlinarith only [mul_le_mul_of_nonneg_right small yp.le,mul_pos ap yp]
  let scale := fun m : ℕ => ‖pole s 0‖^m/(m.factorial:ℝ)
  have scalePos (m : ℕ) : 0<scale m := by
    have rp := norm_pos_iff.mpr (pole_ne_zero s 0)
    dsimp [scale]; positivity
  have id (m : ℕ) : scale m*scaledValue m k s=z m := by dsimp [scale,z,angularValue]; ring
  refine ⟨scale n,scale (n+1),2*a n,θ,1/4,1/2,scalePos _,scalePos _,Apos,yp,?_,?_,by norm_num⟩
  · rw [id]
    change |z n/(2*a n)-Real.cos φ| ≤ 1/4
    rw [show z n/(2*a n)-Real.cos φ = (z n-(2*a n)*Real.cos φ)/(2*a n) by field_simp,
      abs_div,abs_of_pos Apos,div_le_iff₀ Apos]
    linarith only [val]
  · rw [id,id]
    change |(z (n+1)-c*z n)/(2*a n*y)+Real.sin φ| ≤ 1/2
    have vp := mul_pos Apos yp
    rw [show (z (n+1)-c*z n)/(2*a n*y)+Real.sin φ =
      (z (n+1)-c*z n+2*a n*y*Real.sin φ)/(2*a n*y) by field_simp,
      abs_div,abs_of_pos vp,div_le_iff₀ vp]
    linarith only [dif]

end LongCycle
