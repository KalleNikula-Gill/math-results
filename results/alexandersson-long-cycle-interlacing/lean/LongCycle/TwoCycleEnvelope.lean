import LongCycle.TransitionUniform
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace LongCycle
open Complex Filter
open scoped BigOperators

theorem two_cycle_radius_through_three {n k : ℕ} (hk : 86 ≤ k) (hn : n ≤ 3*k) {s : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ 12/5 * Real.sqrt n) :
    ‖pole s 0‖^2 ≤ 76/43*(k:ℝ)*Real.pi^2 ∧
      ‖pole s 0‖/(Real.pi * k) ≤ 18/125 := by
  have k86 : 86 ≤ (k:ℝ) := by exact_mod_cast hk
  have nl : (n:ℝ) ≤ 3*k := by exact_mod_cast hn
  have sq := (sq_le_sq₀ hs (by positivity)).2 ht
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at sq
  have pi2 : (9859/1000:ℝ) ≤ Real.pi^2 := by nlinarith only [Real.pi_gt_d2, sq_nonneg (Real.pi-3.14)]
  have rr : ‖pole s 0‖^2 ≤ 76/43*(k:ℝ)*Real.pi^2 := by
    rw [radius_sq]
    nlinarith only [nl,sq,k86,mul_nonneg (sub_nonneg.mpr pi2)
      (show 0 ≤ (76/43:ℝ)*k-1 by linarith)]
  refine ⟨rr,?_⟩
  rw [div_le_iff₀ (mul_pos Real.pi_pos (by linarith : (0:ℝ) < k))]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have kk := mul_nonneg (sub_nonneg.mpr k86) (Nat.cast_nonneg k)
  have num : (76/43:ℝ)*k ≤ (18/125*(k:ℝ))^2 := by nlinarith only [kk,k86]
  nlinarith only [rr,mul_le_mul_of_nonneg_right num (sq_nonneg Real.pi)]

theorem two_cycle_radius {n k : ℕ} (hk : 86 ≤ k) (hn : n ≤ 3*k-2) {s : ℝ}
    (hs : 0 ≤ s) (ht : s ≤ 12/5 * Real.sqrt n) :
    ‖pole s 0‖^2 ≤ 76/43*(k:ℝ)*Real.pi^2 ∧
      ‖pole s 0‖/(Real.pi * k) ≤ 18/125 :=
  two_cycle_radius_through_three hk (by omega) hs ht

/-- One rational function bounds all nonprincipal pole weights for a moving
degree and cutoff in the two-cycle window. -/
theorem two_cycle_power_profile {k : ℕ} (hk : 86 ≤ k) {s : ℝ}
    (hr : ‖pole s 0‖^2 ≤ 76/43*(k:ℝ)*Real.pi^2) (i : ℕ) :
    ‖poleMultiplier s ((i:ℤ)+1)‖^k ≤
      ((1+(i:ℝ)*(i+1)/38)^43)⁻¹ := by
  let R := ‖pole s 0‖
  let p := ‖pole s ((i:ℤ)+1)‖
  let x := 4*Real.pi^2*(i:ℝ)*(i+1)/R^2
  have rp : 0 < R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have pp : 0 < p := norm_pos_iff.mpr (pole_ne_zero s _)
  have xp : 0 ≤ x := by dsimp [x]; positivity
  have diff : (p/R)^2 = 1+x := by
    have t := pole_norm_sq s ((i:ℤ)+1)
    push_cast at t
    have t' := radius_sq s
    change p^2 = _ at t
    change R^2 = _ at t'
    rw [div_pow]
    dsimp only [x]
    field_simp
    nlinarith only [t,t']
  have k86 : 86 ≤ (k:ℝ) := by exact_mod_cast hk
  have hr' : R^2 ≤ 76/43*(k:ℝ)*Real.pi^2 := hr
  have mag : (i:ℝ)*(i+1)/38 ≤ (k/86:ℝ)*x := by
    dsimp only [x]
    rw [←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos rp)]
    nlinarith only [mul_le_mul_of_nonneg_right hr'
      (show 0 ≤ (i:ℝ)*(i+1) by positivity)]
  have be := one_add_mul_self_le_rpow_one_add (by linarith only [xp] : -1 ≤ x)
    (by linarith : 1 ≤ (k:ℝ)/86)
  have power : (1+(i:ℝ)*(i+1)/38)^43 ≤ (p/R)^k := by
    calc
      _ ≤ ((1+x)^((k:ℝ)/86))^(43:ℕ) := pow_le_pow_left₀ (by positivity)
        ((add_le_add_left mag 1).trans be) 43
      _ = (p/R)^k := by
        rw [←diff,←Real.rpow_mul_natCast (by positivity),←Real.rpow_natCast_mul (by positivity)]
        norm_cast
        rw [show (2:ℝ)*(k/86*43) = k by ring,Real.rpow_natCast]
  have h := one_div_le_one_div_of_le (show 0 < (1+(i:ℝ)*(i+1)/38)^43 by positivity) power
  simpa [poleMultiplier,R,p,one_div,←inv_pow] using h

def secondaryMajorant (j : ℕ) : ℝ :=
  if j = 0 then 221/2000 else (3/100)/((j:ℝ)+1)^4

def weightedSecondaryMajorant (j : ℕ) : ℝ := (2*((j:ℝ)+1)+1)*secondaryMajorant j

theorem secondaryMajorant_pos (j : ℕ) : 0 < secondaryMajorant j := by
  unfold secondaryMajorant; split <;> positivity

theorem two_cycle_secondary_majorant {k : ℕ} (hk : 86 ≤ k) {s : ℝ}
    (hr : ‖pole s 0‖^2 ≤ 76/43*(k:ℝ)*Real.pi^2) (j : ℕ) :
    ‖poleMultiplier s (((j+1:ℕ):ℤ)+1)‖^k ≤ secondaryMajorant j := by
  have pr := two_cycle_power_profile hk hr (j+1)
  apply pr.trans
  rcases j with _|j
  · norm_num [secondaryMajorant]
  let i : ℝ := (j:ℝ)+2
  have i2 : 2 ≤ i := by dsimp [i]; linarith [show (0:ℝ) ≤ j from Nat.cast_nonneg j]
  let x := (i*(i+1)-6)/44
  have ix : 0 ≤ i*(i+1)-6 := by nlinarith only [mul_nonneg (sub_nonneg.mpr i2) (show 0 ≤ i+3 by linarith)]
  have xp : 0 ≤ x := div_nonneg ix (by norm_num)
  have base : i/2 ≤ (1+x)^(10:ℕ) := by
    apply le_trans _ (one_add_mul_le_pow (by linarith only [xp]) 10)
    dsimp only [x]
    norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr i2) (show 0 ≤ i+4/5 by linarith)]
  have fac : 1+i*(i+1)/38 = (22/19)*(1+x) := by dsimp [x]; ring
  have cmp : (i/2)^4 ≤ (1+x)^43 := by
    calc
      _ ≤ ((1+x)^10)^4 := pow_le_pow_left₀ (by linarith) base 4
      _ ≤ _ := by rw [←pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have cst : (1600/3:ℝ) ≤ (22/19)^43 := by norm_num
  have low : (100/3)*i^4 ≤ (1+i*(i+1)/38)^43 := by
    rw [fac,mul_pow]
    convert mul_le_mul cst cmp (by positivity) (by positivity) using 1
    ring
  simp only [secondaryMajorant,Nat.succ_ne_zero,if_false,Nat.cast_succ]
  change ((1+((j:ℝ)+1+1)*((j:ℝ)+1+1+1)/38)^43)⁻¹ ≤ _
  rw [show (j:ℝ)+1+1 = i by dsimp [i]; ring]
  change ((1+i*(i+1)/38)^43)⁻¹ ≤ (3/100)/i^4
  rw [le_div_iff₀ (by positivity : 0 < i^4),inv_mul_eq_div,div_le_iff₀ (by positivity)]
  linarith only [low]

theorem two_cycle_majorant_sums :
    (Summable secondaryMajorant ∧ ∑' j, secondaryMajorant j ≤ 3/25) ∧
    (Summable weightedSecondaryMajorant ∧ ∑' j, weightedSecondaryMajorant j ≤ 37/100) := by
  let g (j : ℕ) := 1/((j:ℝ)+2)^2
  have ⟨sg',tg'⟩ := reciprocal_grid (by norm_num : (0:ℝ)<1)
  have eg : (fun j : ℕ => 1/(1+1*((j:ℝ)+1))^2) = g := by
    ext j
    dsimp [g]
    ring
  rw [eg] at sg' tg'
  have tg : ∑' j, g j ≤ 1 := by simpa using tg'
  have tail (j : ℕ) : secondaryMajorant (j+1) ≤ (3/400)*g j ∧
      weightedSecondaryMajorant (j+1) ≤ (3/80)*g j := by
    simp only [secondaryMajorant,weightedSecondaryMajorant,Nat.succ_ne_zero,if_false,Nat.cast_add,Nat.cast_one,g]
    have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
    constructor <;> field_simp <;> nlinarith only [j0,sq_nonneg (j:ℝ)]
  have accum (a : ℕ → ℝ) (c : ℝ) (ca : 0 ≤ c) (pos : ∀ j, 0 ≤ a j)
      (hb : ∀ j, a (j+1) ≤ c*g j) : Summable a ∧ ∑' j, a j ≤ a 0+c := by
    have maj := sg'.mul_left c
    have sa := Summable.of_nonneg_of_le (fun j => pos (j+1)) hb maj
    have sm : Summable a := (summable_nat_add_iff 1).mp sa
    refine ⟨sm,?_⟩
    rw [sm.tsum_eq_zero_add,add_le_add_iff_left]
    apply (sa.tsum_le_tsum hb maj).trans
    rw [tsum_mul_left]
    simpa using mul_le_mul_of_nonneg_left tg ca
  obtain ⟨sa,va⟩ := accum _ (3/400) (by norm_num) (fun j => (secondaryMajorant_pos j).le)
    (fun j => (tail j).1)
  obtain ⟨sb,vb⟩ := accum weightedSecondaryMajorant (3/80) (by norm_num) (fun j => mul_nonneg (by positivity) (secondaryMajorant_pos j).le)
    (fun j => (tail j).2)
  exact ⟨⟨sa,va.trans (by norm_num [secondaryMajorant])⟩,
    ⟨sb,vb.trans (by norm_num [weightedSecondaryMajorant,secondaryMajorant])⟩⟩

end LongCycle
