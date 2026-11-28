import LongCycle.PoleProduct
import LongCycle.DividedDifference

noncomputable section
namespace LongCycle

open Complex PowerSeries
open scoped BigOperators PowerSeries

def geometricFactor (w : ℂ) : ℂ⟦X⟧ := PowerSeries.mk (w^·)

/-- The shifts at or above the restriction, before division by the linear
denominator of a pole. -/
def cycleShiftSeries (k : ℕ) (w : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => if k≤n then (cycleDelta k n:ℂ)*w^n else 0

private def poleLinear (w : ℂ) : ℂ⟦X⟧ := 1 - PowerSeries.C w * PowerSeries.X

private theorem geometric_cancel (w : ℂ) : geometricFactor w * poleLinear w = 1 := by
  apply PowerSeries.ext
  intro n
  rw [poleLinear,mul_sub,mul_one,←mul_assoc,map_sub]
  cases n with
  | zero =>
    simp [geometricFactor,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    simp [PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mul_C,geometricFactor,pow_succ]

/-- The exact expansion of a model factor into shifts and one geometric
denominator; this includes the unit term from the empty permutation. -/
theorem cycleFactor_shifts {k : ℕ} (hk : 3≤k) (w : ℂ) :
    cycleFactor k w = 1 + cycleShiftSeries k w * geometricFactor w := by
  have short (m : ℕ) (hm : 0<m) (h : m<k) : cycleProbability k m = 0 := by
    simp [cycleProbability,realE,no_short_row hm h]
  have un : cycleProbability k 0=1 := by simp [cycleProbability,realE,empty_row]
  have eq : (cycleFactor k w-1)*poleLinear w = cycleShiftSeries k w := by
    apply PowerSeries.ext
    intro n
    rw [poleLinear,mul_sub,mul_one,←mul_assoc,map_sub]
    cases n with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply,cycleFactor,cycleShiftSeries,
        PowerSeries.constantCoeff_mk,un,show ¬k≤0 by omega]
    | succ n =>
      simp only [PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mul_C,map_sub,
        cycleFactor,cycleShiftSeries,PowerSeries.coeff_mk,PowerSeries.coeff_one,
        Nat.succ_ne_zero,if_false,sub_zero]
      by_cases hn : n=0
      · subst n
        simp [short 1 (by omega) (by omega),un,show ¬k≤0+1 by omega]
      by_cases good : k≤n+1
      · simp [good,hn,cycleDelta,pow_succ]; ring
      · simp [good,hn,short n (by omega) (by omega),short (n+1) (by omega) (by omega)]
  rw [←eq,mul_assoc,mul_comm (poleLinear w),geometric_cancel,mul_one]
  ring

/-- Finite expansion by the set of selected poles. -/
theorem poleProduct_subsets {k : ℕ} (hk : 3≤k) (s : ℝ) (T : Finset ℤ) :
    poleProduct k s T = ∑ U ∈ T.powerset,
      (∏ d ∈ U, cycleShiftSeries k ((‖pole s 0‖:ℂ)/pole s d)) *
      ∏ d ∈ U, geometricFactor ((‖pole s 0‖:ℂ)/pole s d) := by
  simp only [poleProduct,cycleFactor_shifts hk,Finset.prod_one_add,Finset.prod_mul_distrib]

private theorem basisDivisor_form {a b : ℂ} (ha : a≠0) (hb : b≠0) :
    ((Lagrange.basisDivisor a⁻¹ b⁻¹ : Polynomial ℂ):ℂ⟦X⟧) =
      PowerSeries.C (1-b/a)⁻¹ * poleLinear b := by
  have id : (a⁻¹-b⁻¹)⁻¹=(1-b/a)⁻¹*(-b) := by
    have dif : a⁻¹-b⁻¹=(1-b/a)/(-b) := by field_simp [ha,hb]; ring
    rw [dif,inv_div,div_eq_mul_inv,mul_comm]
  have lin : PowerSeries.C (-b) * (PowerSeries.X - PowerSeries.C b⁻¹) = poleLinear b := by
    rw [mul_sub,←map_mul]
    simp [poleLinear,hb]; ring
  simp only [Lagrange.basisDivisor,Polynomial.coe_mul,Polynomial.coe_sub,
    Polynomial.coe_C,Polynomial.coe_X,id,map_mul,mul_assoc,lin]

/-- The ordinary nonnegative-order partial fractions for a product of
distinct linear denominators. -/
theorem geometricProduct_partialFractions {ι : Type*} [DecidableEq ι]
    (T : Finset ι) (w : ι → ℂ) (hT : T.Nonempty) (inj : Set.InjOn w T)
    (nz : ∀ i ∈ T, w i ≠ 0) :
    (∏ i ∈ T, geometricFactor (w i)) = ∑ i ∈ T,
      PowerSeries.C (∏ j ∈ T.erase i, (1-w j/w i)⁻¹) * geometricFactor (w i) := by
  have ni : Set.InjOn (fun i => (w i)⁻¹) T := fun i hi j hj he =>
    inj hi hj (inv_injective he)
  have partition := congrArg (Polynomial.coeToPowerSeries.ringHom (R:=ℂ))
    (Lagrange.sum_basis ni hT)
  simp only [Lagrange.basis,map_sum,map_prod,map_one,Polynomial.coeToPowerSeries.ringHom_apply] at partition
  have term (i : ι) (hi : i∈T) :
      (∏ j ∈ T.erase i, ((Lagrange.basisDivisor (w i)⁻¹ (w j)⁻¹ : Polynomial ℂ):ℂ⟦X⟧)) =
        PowerSeries.C (∏ j ∈ T.erase i, (1-w j/w i)⁻¹) * ∏ j ∈ T.erase i, poleLinear (w j) := by
    rw [map_prod,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have mem := Finset.mem_erase.mp hj
    exact basisDivisor_form (nz i hi) (nz j mem.2)
  have part : (∑ i ∈ T, PowerSeries.C (∏ j ∈ T.erase i, (1-w j/w i)⁻¹) *
      ∏ j ∈ T.erase i, poleLinear (w j)) = 1 :=
    (Finset.sum_congr rfl term).symm.trans partition
  calc
    _ = (∑ i ∈ T, PowerSeries.C (∏ j ∈ T.erase i, (1-w j/w i)⁻¹) *
        ∏ j ∈ T.erase i, poleLinear (w j)) * ∏ i ∈ T, geometricFactor (w i) := by rw [part,one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have cancel : (∏ j ∈ T.erase i, poleLinear (w j)) *
          ∏ j ∈ T.erase i, geometricFactor (w j) = 1 := by
        rw [←Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun j _ => (mul_comm _ _).trans (geometric_cancel _)
      rw [←Finset.mul_prod_erase T (fun j => geometricFactor (w j)) hi]
      linear_combination (PowerSeries.C (∏ j ∈ T.erase i, (1-w j/w i)⁻¹)*geometricFactor (w i))*cancel

/-- The coefficient for a prescribed total shift `D` before the scalar
weight supplied by the shift coefficients themselves. -/
def shiftedGeometricProduct {ι : Type*} (T : Finset ι) (w : ι → ℂ) (D : ℕ) : ℂ⟦X⟧ :=
  PowerSeries.X^D * ∏ i ∈ T, geometricFactor (w i)

private theorem shiftedGeometric_coeff {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (w : ι → ℂ) (hT : T.Nonempty) (inj : Set.InjOn w T) (nz : ∀ i∈T, w i ≠ 0)
    (m D : ℕ) : PowerSeries.coeff m (shiftedGeometricProduct T w D) =
      if D≤m then ∑ i ∈ T, w i^(m-D) * ∏ j ∈ T.erase i, (1-w j/w i)⁻¹ else 0 := by
  rw [shiftedGeometricProduct,PowerSeries.coeff_X_pow_mul',geometricProduct_partialFractions T w hT inj nz]
  simp only [map_sum,PowerSeries.coeff_C_mul,geometricFactor,PowerSeries.coeff_mk]
  split_ifs
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rfl

private theorem shiftedGeometric_coeff_to_succ {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (w : ι → ℂ) (card : 2≤T.card) (inj : Set.InjOn w T) (nz : ∀ i∈T, w i ≠ 0)
    {m D : ℕ} (h : D≤m+1) : PowerSeries.coeff m (shiftedGeometricProduct T w D) =
      ∑ i ∈ T, w i^((m:ℤ)-(D:ℤ)) * ∏ j ∈ T.erase i, (1-w j/w i)⁻¹ := by
  rw [shiftedGeometric_coeff T w (Finset.card_pos.mp (by omega)) inj nz]
  by_cases good : D≤m
  · rw [if_pos good,←Nat.cast_sub good]
    simp
  · have d : D=m+1 := by omega
    have e : (m:ℤ)-(D:ℤ) = -1 := by omega
    rw [if_neg good,e]
    simpa using (divided_difference_cancellation T w card inj nz).symm

/-- For at least two selected poles the difference at two consecutive
orders has the larger cutoff in *both* terms. At the exceptional shift
`D=n+1` this follows from the divided difference at exponent minus one. -/
theorem shiftedGeometric_difference {ι : Type*} [DecidableEq ι] (T : Finset ι)
    (w : ι → ℂ) (card : 2≤T.card) (inj : Set.InjOn w T) (nz : ∀ i∈T, w i ≠ 0)
    (n D : ℕ) (c : ℂ) :
    PowerSeries.coeff (n+1) (shiftedGeometricProduct T w D) -
      c*PowerSeries.coeff n (shiftedGeometricProduct T w D) =
      if D≤n+1 then ∑ i ∈ T, (w i-c)*w i^((n:ℤ)-(D:ℤ)) *
        ∏ j ∈ T.erase i, (1-w j/w i)⁻¹ else 0 := by
  have hT : T.Nonempty := Finset.card_pos.mp (by omega)
  by_cases good : D≤n+1
  · rw [if_pos good,shiftedGeometric_coeff_to_succ T w card inj nz good,
      shiftedGeometric_coeff_to_succ T w card inj nz (Nat.le_succ_of_le good),
      Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have eq : ((n+1:ℕ):ℤ)-(D:ℤ)=((n:ℤ)-(D:ℤ))+1 := by omega
    rw [eq,zpow_add_one₀ (nz i hi)]
    ring
  · simp [shiftedGeometric_coeff T w hT inj nz,good,show ¬ D≤n by omega]

/-- The consecutive-order cutoff identity applied to the actual poles,
with no separation assumptions on their arguments or moduli. -/
theorem poleShift_difference (s : ℝ) (T : Finset ℤ) (card : 2≤T.card) (n D : ℕ) (c : ℂ) :
    let w := fun i : ℤ => (‖pole s 0‖:ℂ)/pole s i
    PowerSeries.coeff (n+1) (shiftedGeometricProduct T w D) -
      c*PowerSeries.coeff n (shiftedGeometricProduct T w D) =
      if D≤n+1 then ∑ i ∈ T, (w i-c)*w i^((n:ℤ)-(D:ℤ)) *
        ∏ j ∈ T.erase i, (1-w j/w i)⁻¹ else 0 := by
  dsimp only
  have rn : (‖pole s 0‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr (pole_ne_zero s 0))
  apply shiftedGeometric_difference T _ card
  · intro i hi j hj e
    have eq := (div_eq_div_iff (pole_ne_zero s i) (pole_ne_zero s j)).mp e
    exact pole_injective s (mul_left_cancel₀ rn eq).symm
  · exact fun i _ => div_ne_zero rn (pole_ne_zero s i)

end LongCycle
