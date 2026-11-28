import LongCycle.IdentifyAmplitudes
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

noncomputable section
namespace LongCycle
open Complex Filter PowerSeries
open scoped Topology BigOperators PowerSeries

def shiftValue (k : ℕ) (z : ℂ) : ℂ := ∑' d, coeff d (cycleShiftSeries k z)

private theorem shift_product_prefix {k : ℕ} (hk : 3≤k) {ι : Type*} (T : Finset ι)
    (z : ι→ℂ) (hz : ∀i∈T,‖z i‖≤1) (N : ℕ) :
    (∑ d ∈ Finset.range N, ‖coeff d (∏i∈T,cycleShiftSeries k (z i))‖) ≤
      (2/(k:ℝ))^T.card * ∏i∈T,‖z i‖^k :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (show N≤N+1 by omega))
    (by intros; positivity)).trans (prefixNorm_selected_shifts hk T z hz N)

private theorem summable_shift_product {k : ℕ} (hk : 3≤k) {ι : Type*} (T : Finset ι)
    (z : ι→ℂ) (hz : ∀i∈T,‖z i‖≤1) :
    Summable (fun d => ‖coeff d (∏i∈T,cycleShiftSeries k (z i))‖) :=
  summable_of_sum_range_le (fun _ => norm_nonneg _) (shift_product_prefix hk T z hz)

private theorem summable_shift {k : ℕ} (hk : 3≤k) (z : ℂ) (hz : ‖z‖≤1) :
    Summable (fun d => ‖coeff d (cycleShiftSeries k z)‖) := by
  simpa using summable_shift_product hk ({0} : Finset ℕ) (fun _ => z) (fun _ _ => hz)

theorem norm_shiftValue {k : ℕ} (hk : 3≤k) (z : ℂ) (hz : ‖z‖≤1) :
    ‖shiftValue k z‖ ≤ (2/(k:ℝ))*‖z‖^k := by
  apply (norm_tsum_le_tsum_norm (summable_shift hk z hz)).trans
  apply Real.tsum_le_of_sum_range_le (fun _ => norm_nonneg _)
  intro N
  simpa using shift_product_prefix hk ({0} : Finset ℕ) (fun _ => z) (fun _ _ => hz) N

private theorem shift_product_eval {k : ℕ} (hk : 3≤k) {ι : Type*} (T : Finset ι)
    (z : ι→ℂ) (hz : ∀i∈T,‖z i‖≤1) :
    ∑' d, coeff d (∏i∈T,cycleShiftSeries k (z i)) = ∏i∈T,shiftValue k (z i) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [PowerSeries.coeff_one]
  | @insert i T hi ih =>
    have hzT := fun j (hj : j∈T) => hz j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,←ih hzT,shiftValue,
      tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (summable_shift hk (z i) (hz i (Finset.mem_insert_self _ _)))
        (summable_shift_product hk T z hzT)]
    simp_rw [PowerSeries.coeff_mul]

private theorem rescale_shift (k : ℕ) (z a : ℂ) :
    PowerSeries.rescale a (cycleShiftSeries k z) = cycleShiftSeries k (z*a) := by
  apply PowerSeries.ext
  intro d
  rw [coeff_rescale]
  simp only [cycleShiftSeries,coeff_mk]
  split_ifs
  · rw [mul_pow]; ring
  · simp

theorem shiftValue_at_one_lower {k : ℕ} (hk : 3≤k) : 1/(2*(k:ℝ)) ≤ ‖shiftValue k 1‖ := by
  have lim : Tendsto (fun N => ∑ d ∈ Finset.range (N+1),coeff d (cycleShiftSeries k 1))
      atTop (𝓝 (shiftValue k 1)) :=
    ((summable_shift hk 1 (by simp)).of_norm.hasSum.tendsto_sum_nat).comp
      (tendsto_add_atTop_nat 1)
  apply ge_of_tendsto lim.norm
  filter_upwards [eventually_ge_atTop k] with N hN
  have e := congrArg (coeff (R:=ℂ) N) (cycleFactor_shifts hk 1)
  simp only [map_add,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    geometricFactor,coeff_mk,one_pow,mul_one,coeff_one,show N≠0 by omega,
    if_false,zero_add,cycleFactor] at e
  change 1/(2*(k:ℝ)) ≤ ‖∑ d ∈ Finset.range (N+1),coeff d (cycleShiftSeries k 1)‖
  rw [←e,Complex.norm_real,Real.norm_eq_abs]
  have kp : (3:ℝ)≤k := by exact_mod_cast hk
  exact (one_div_le_one_div_of_le (by linarith only [kp]) (show 2*(k:ℝ)-1≤2*k by linarith)).trans
    ((probability_bounds hk hN).1.trans (le_abs_self _))

private theorem rescaled_coeff (k d : ℕ) {ι : Type*} (U : Finset ι) (w : ι→ℂ) (i : ι) :
    coeff d (∏ j∈U,cycleShiftSeries k (w j))*(w i)⁻¹^d =
      coeff d (∏ j∈U,cycleShiftSeries k (w j/w i)) := by
  rw [mul_comm,←PowerSeries.coeff_rescale,map_prod]
  simp_rw [rescale_shift,div_eq_mul_inv]

/-- Removing the degree cap for a fixed set of poles gives the ordinary product
of the evaluations of the other factors at a unit-modulus pivot. -/
theorem cappedAmplitude_unit_limit {k : ℕ} (hk : 3≤k) {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w : ι→ℂ) (hw : ∀j∈S, ‖w j‖≤1) (i : ι) (hi : i∈S) (unit : ‖w i‖=1) :
    Tendsto (fun cap => cappedAmplitude k S w cap i) atTop
      (𝓝 (shiftValue k 1 * ∏ j∈S.erase i, (1+(1-w j/w i)⁻¹*shiftValue k (w j/w i)))) := by
  classical
  have nz : w i≠0 := by intro h; simp [h] at unit
  let z := fun j => w j/w i
  let f := fun U : Finset ι => if i∈U then
    (∏ j∈U.erase i,(1-z j)⁻¹)*∏j∈U,shiftValue k (z j) else 0
  have lim : Tendsto (fun N => cappedAmplitude k S w N i) atTop (𝓝 (∑ U∈S.powerset,f U)) := by
    unfold cappedAmplitude
    apply tendsto_finset_sum
    intro U hU
    by_cases hit : i∈U
    · simp only [f,if_pos hit,rescaled_coeff]
      have hz (j : ι) (hj : j∈U) : ‖z j‖≤1 := by
        simpa [z,norm_div,unit] using hw j (Finset.mem_powerset.mp hU hj)
      have tsum := (summable_shift_product hk U z hz).of_norm.hasSum.tendsto_sum_nat
      rw [shift_product_eval hk U z hz] at tsum
      exact tendsto_const_nhds.mul (tsum.comp (tendsto_add_atTop_nat 1))
    · simp [hit,f]
  have ni := Finset.notMem_erase i S
  have eq := Finset.sum_powerset_insert ni f
  rw [Finset.insert_erase hi] at eq
  have zero : ∑ U ∈ (S.erase i).powerset,f U=0 := Finset.sum_eq_zero fun U hU =>
    if_neg (fun u => ni (Finset.mem_powerset.mp hU u))
  rw [eq,zero,zero_add] at lim
  convert lim using 2
  rw [Finset.prod_one_add,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro U hU
  have no : i∉U := fun u => ni (Finset.mem_powerset.mp hU u)
  simp [f,z,Finset.erase_insert no,no,Finset.prod_mul_distrib,nz]
  ring

private theorem exp_minorant {x : ℝ} (hx : 0≤x) (hu : x≤129/200) :
    Real.exp (-(33/20)*x) ≤ 1-x := by
  have base : Real.exp (-((33/20)*(129/200))) ≤ 71/200 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have e := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1) 6
    norm_num [Finset.sum_range_succ,Nat.factorial] at e
    have c := Real.add_one_le_exp (257/4000:ℝ)
    have m := mul_le_mul (show 27/10≤Real.exp 1 by linarith only [e]) c (by norm_num) (Real.exp_pos 1).le
    rw [←Real.exp_add] at m
    norm_num at m ⊢
    linarith only [m]
  have u : 0≤x/(129/200) := by positivity
  have v : 0≤1-x/(129/200) := by linarith only [hu]
  have c : Real.exp ((1-x/(129/200))*0+(x/(129/200))*(-((33/20)*(129/200)))) ≤
      (1-x/(129/200))*Real.exp 0+(x/(129/200))*Real.exp (-((33/20)*(129/200))) :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) v u (by ring)
  rw [Real.exp_zero] at c
  calc
    _ = Real.exp ((1-x/(129/200))*0+(x/(129/200))*(-((33/20)*(129/200)))) := by ring_nf
    _ ≤ _ := c
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left base u]

/-- A lower bound for the residue accumulated over a finite set. -/
private theorem finite_unit_product_lower {k : ℕ} (hk : 3≤k) {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w : ι→ℂ) (hw : ∀j∈S,‖w j‖≤1) (i : ι) (unit : ‖w i‖=1)
    (small : ∀j∈S.erase i, (2/(k:ℝ))*(‖w j‖^k/‖1-w j/w i‖)≤129/200) :
    1/(2*(k:ℝ))*Real.exp (-(33/10)*poleInteraction k S w i) ≤
       ‖shiftValue k 1 * ∏ j∈S.erase i, (1+(1-w j/w i)⁻¹*shiftValue k (w j/w i))‖ := by
  let v (j : ι) := (2/(k:ℝ))*(‖w j‖^k/‖1-w j/w i‖)
  have point (j) (hj : j∈S.erase i) :
      Real.exp (-(33/20)*v j) ≤ ‖1+(1-w j/w i)⁻¹*shiftValue k (w j/w i)‖ := by
    have hz : ‖w j/w i‖ = ‖w j‖ := by rw [norm_div,unit,div_one]
    have delta := norm_shiftValue hk (w j/w i) (hz.trans_le (hw j (Finset.mem_of_mem_erase hj)))
    rw [hz] at delta
    have ub : ‖(1-w j/w i)⁻¹*shiftValue k (w j/w i)‖≤v j := by
      rw [norm_mul,norm_inv]
      apply (mul_le_mul_of_nonneg_left delta (by positivity : 0≤‖1-w j/w i‖⁻¹)).trans
      dsimp only [v]
      exact le_of_eq (by simp only [div_eq_mul_inv]; ring)
    have tri' := norm_sub_le (1+(1-w j/w i)⁻¹*shiftValue k (w j/w i))
      ((1-w j/w i)⁻¹*shiftValue k (w j/w i))
    simp only [add_sub_cancel_right,norm_one] at tri'
    exact (exp_minorant (x:=v j) (by dsimp [v]; positivity) (small j hj)).trans (by linarith only [ub,tri'])
  rw [norm_mul,norm_prod]
  apply mul_le_mul (shiftValue_at_one_lower hk) _ (Real.exp_pos _).le (norm_nonneg _)
  calc
    _ = Real.exp (∑ j∈S.erase i, -(33/20)*v j) := by
      congr 1
      simp only [v,poleInteraction,←Finset.mul_sum]
      ring
    _ = _ := Real.exp_sum _ _
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) point

private theorem joint_lower {ι : Type*} (x : Finset ι×ℕ → ℝ) {h lo : ℝ}
    (joint : Tendsto x atTop (𝓝 h)) (i : ι)
    (each : ∀ S : Finset ι, i∈S → ∃ a, lo≤a ∧ Tendsto (fun N => x (S,N)) atTop (𝓝 a)) :
    lo≤h := by
  classical
  by_contra! bad
  obtain ⟨q,hq,ql⟩ := exists_between bad
  obtain ⟨⟨S,N⟩,all⟩ := eventually_atTop.mp (joint.eventually_lt_const hq)
  obtain ⟨a,la,lim⟩ := each (insert i S) (Finset.mem_insert_self _ _)
  have aq : a≤q := le_of_tendsto lim (by
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (all (insert i S,m) ⟨Finset.subset_insert _ _,hm⟩).le)
  exact (not_lt_of_ge (la.trans aq)) ql

/-- Reciprocal principal-amplitude bound involving the full pivot interaction.
Only the one-factor majorant must lie below 129/200. -/
theorem principal_amplitude_lower {k : ℕ} (hk : 3≤k) {s : ℝ} (hs : 0≤s)
    (t V : ℝ) (ht : 1<t) (var : ∀ N, (∑ v ∈ Finset.range (N+1),
      if k≤v then |cycleDelta k v| * t^v else 0) ≤ V)
    (D : Finset ℤ) (hD : ∀ i : ℤ, i∈D ↔ 1<‖normalizedPole s i‖*t)
    (B : ℝ) (hB : ∀ S, tiltBudget k s V S 0 ≤ B) (U : ℝ)
    (small : ∀j : ℤ, j≠0 → (2/(k:ℝ))*(‖normalizedPole s j‖^k/
       ‖1-normalizedPole s j/normalizedPole s 0‖)≤129/200)
    (inter : ∀ S : Finset ℤ, poleInteraction k S (normalizedPole s) 0 ≤ U) :
    1/(2*(k:ℝ)*‖poleAmplitude k s 0‖) ≤ Real.exp ((33/10)*U) := by
  let w := normalizedPole s
  have hw (j : ℤ) : ‖w j‖≤1 := by
    change ‖(‖pole s 0‖:ℂ)/pole s j‖≤1
    simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm]
    exact (div_le_one (norm_pos_iff.mpr (pole_ne_zero s j))).2 (nearest_pole s j)
  have wit : ‖w 0‖=1 := by simp [w,normalizedPole,norm_ne_zero_iff.mpr (pole_ne_zero s 0)]
  have mem : (0:ℤ)∈D := (hD 0).2 (by change 1<‖w 0‖*t; rwa [wit,one_mul])
  have joint := (cappedAmplitude_tendsto hk hs t V ht var D hD B hB 0 mem).norm
  have abs : 1/(2*(k:ℝ))*Real.exp (-(33/10)*U) ≤ ‖poleAmplitude k s 0‖ := by
    apply joint_lower (fun x : Finset ℤ × ℕ => ‖cappedAmplitude k x.1 w x.2 0‖) joint 0
    intro S hi
    refine ⟨_,?_,(cappedAmplitude_unit_limit hk S w (fun j _ => hw j) 0 hi wit).norm⟩
    apply le_trans _ (finite_unit_product_lower hk S w (fun j _ => hw j) 0 wit
      (fun j hj => small j (Finset.ne_of_mem_erase hj)))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [inter S])) (by positivity)
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have pos := lt_of_lt_of_le (show 0<1/(2*(k:ℝ))*Real.exp (-(33/10)*U) by positivity) abs
  rw [div_le_iff₀ (by positivity)]
  rw [show -(33/10)*U = -((33/10)*U) by ring,Real.exp_neg] at abs
  have z := mul_le_mul_of_nonneg_right abs (mul_nonneg (show 0≤2*(k:ℝ) by positivity)
    (Real.exp_pos ((33/10)*U)).le)
  field_simp [kp.ne',(Real.exp_pos ((33/10)*U)).ne'] at z
  rw [show (33/10)*U=33*U/10 by ring]
  nlinarith only [z]

end LongCycle
