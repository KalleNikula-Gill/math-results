import LongCycle.FixedPhase
import LongCycle.CycleVariation
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section
namespace LongCycle

open Complex Filter PowerSeries
open scoped BigOperators Topology PowerSeries

/-- The factor `h(wX)` in the normalized pole product. Its coefficients are
the unweighted long-cycle probabilities of the permutation model. -/
def cycleFactor (k : ℕ) (w : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => (cycleProbability k n : ℂ) * w^n

/-- Coefficients of the logarithmic derivative of a single factor. -/
def cycleLogDerivative (k : ℕ) (w : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun j => if k ≤ j+1 then w^(j+1) else 0

/-- We allow arbitrary finite subsets of all odd poles. -/
def poleProduct (k : ℕ) (s : ℝ) (T : Finset ℤ) : ℂ⟦X⟧ :=
  ∏ d ∈ T, cycleFactor k ((‖pole s 0‖:ℂ)/pole s d)

private theorem normalize_assembly (u g : ℕ → ℂ) (r : ℂ) (n : ℕ)
    (h : u (n+1) = ∑ j ∈ Finset.range (n+1), (n.choose j : ℂ) * g j * u (n-j)) :
    (r^(n+1)*u (n+1)/((n+1).factorial:ℂ))*((n:ℂ)+1) =
      ∑ j ∈ Finset.range (n+1),
        (r^(j+1)*g j/(j.factorial:ℂ)) * (r^(n-j)*u (n-j)/((n-j).factorial:ℂ)) := by
  rw [h,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Finset.mul_sum,
    Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have fac : (n.choose j:ℂ)*(j.factorial:ℂ)*((n-j).factorial:ℂ)=(n.factorial:ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial le
  rw [show n+1=j+1+(n-j) by omega,pow_add]
  have f0 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have f1 : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have f2 : ((n-j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-j)
  have fn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [f0,f1,f2,fn]
  linear_combination (r^(j+1)*g j*r^(n-j)*u (n-j))*fac

private theorem mass_assembly (k n : ℕ) (hk : 3≤k) :
    (((realE (n+1) k).eval 1 : ℝ) : ℂ) =
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℂ) *
        (if k ≤ j+1 then (j.factorial:ℂ) else 0) * (((realE (n-j) k).eval 1:ℝ):ℂ) := by
  have h := congrArg (fun p : Polynomial ℤ => (((p.map (Int.castRingHom ℝ)).eval 1 : ℝ) : ℂ))
    (distinguished_cycle_recurrence n k (by omega))
  simp only [Polynomial.map_sum,Polynomial.eval_finset_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.eval_mul,Polynomial.eval_C,Int.coe_castRingHom,Int.cast_natCast] at h
  rw [Finset.sum_filter,Finset.sum_range_succ'] at h
  simp only [if_neg (by omega : ¬k≤0),add_zero,Nat.add_sub_cancel,Nat.add_sub_add_right] at h
  erw [Complex.ofReal_sum] at h
  refine h.trans (Finset.sum_congr rfl ?_)
  intro j hj
  by_cases good : k≤j+1
  · rw [if_pos good,if_pos good]
    change (((n.choose j:ℝ) * (realE (j+1) (j+1)).eval 1 * (realE (n-j) k).eval 1:ℝ):ℂ) = _
    simp [single_mass (j+1) (by omega : 3 ≤ j+1)]
  · simp [good]

/-- The differential equation for the single factor, derived from cycle
assembly on permutations, is valid at every formal order. -/
theorem cycleFactor_derivative (k : ℕ) (hk : 3≤k) (w : ℂ) :
    (cycleFactor k w).derivativeFun = cycleLogDerivative k w * cycleFactor k w := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivativeFun,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [cycleFactor,cycleLogDerivative,PowerSeries.coeff_mk]
  have h := normalize_assembly (fun i => (((realE i k).eval 1:ℝ):ℂ))
    (fun j => if k≤j+1 then (j.factorial:ℂ) else 0) w n (mass_assembly k n hk)
  dsimp only at h
  have left : (cycleProbability k (n+1):ℂ)*w^(n+1) =
      w^(n+1)*(((realE (n+1) k).eval 1:ℝ):ℂ)/((n+1).factorial:ℂ) := by
    simp [cycleProbability]; ring
  rw [left,h]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases good : k≤j+1
  · have f1 : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    simp only [if_pos good,mul_div_cancel_right₀ _ f1,cycleProbability,Complex.ofReal_div,
      Complex.ofReal_natCast]
    ring
  · simp [good]

theorem poleProduct_derivative (k : ℕ) (hk : 3≤k) (s : ℝ) (T : Finset ℤ) :
    (poleProduct k s T).derivativeFun =
      (∑ d ∈ T, cycleLogDerivative k ((‖pole s 0‖:ℂ)/pole s d)) * poleProduct k s T := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [poleProduct,PowerSeries.derivativeFun_one]
  | @insert d T hd ih =>
    rw [show poleProduct k s (insert d T) = cycleFactor k ((‖pole s 0‖:ℂ)/pole s d) *
          poleProduct k s T by simp [poleProduct,hd]]
    rw [PowerSeries.derivativeFun_mul,cycleFactor_derivative k hk,ih,Finset.sum_insert hd]
    simp only [smul_eq_mul]
    ring

private theorem poleProduct_recurrence (k : ℕ) (hk : 3≤k) (s : ℝ) (T : Finset ℤ) (n : ℕ) :
    PowerSeries.coeff (n+1) (poleProduct k s T) * ((n:ℂ)+1) =
      ∑ j ∈ Finset.range (n+1),
        (∑ d ∈ T, if k≤j+1 then ((‖pole s 0‖:ℂ)/pole s d)^(j+1) else 0) *
          PowerSeries.coeff (n-j) (poleProduct k s T) := by
  have h := congrArg (PowerSeries.coeff n) (poleProduct_derivative k hk s T)
  simpa only [PowerSeries.coeff_derivativeFun,PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum,cycleLogDerivative,PowerSeries.coeff_mk]
    using h

private def scaledLogCoeff (k : ℕ) (s : ℝ) (j : ℕ) : ℂ :=
  (‖pole s 0‖ : ℂ)^(j+1) *
    ((if k≤j+1 then cycleKernel (j+1) s else 0 : ℝ):ℂ)/(j.factorial:ℂ)

private theorem scaledLogCoeff_hasSum {k : ℕ} (hk : 3≤k) {s : ℝ}
    (hs : 0≤s) (j : ℕ) :
    HasSum (fun d : ℤ => if k≤j+1 then ((‖pole s 0‖:ℂ)/pole s d)^(j+1) else 0)
      (scaledLogCoeff k s j) := by
  by_cases good : k≤j+1
  · have sm : Summable (fun d : ℤ => ‖(1:ℂ)/(pole s d)^(j+1)‖) :=
      .of_nonneg_of_le (fun _ => norm_nonneg _) (pole_term_bound s (j+1))
        (poleMajorant_summable (j+1) (by omega))
    have h := (sm.of_norm.hasSum).mul_left ((‖pole s 0‖:ℂ)^(j+1))
    simp only [if_pos good,scaledLogCoeff,cycleKernel,if_neg (by omega : j+1≠1),
      single_poles hs j (by omega)]
    have fac : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    rw [show (‖pole s 0‖:ℂ)^(j+1) * ((j.factorial:ℂ) *
        ∑' d : ℤ, 1/pole s d^(j+1))/(j.factorial:ℂ) =
        (‖pole s 0‖:ℂ)^(j+1)*(∑' d : ℤ, 1/pole s d^(j+1)) by field_simp]
    convert h using 1
    ext d
    rw [div_pow,one_div,div_eq_mul_inv]
  · simp [good,scaledLogCoeff,hasSum_zero]

private theorem angularValue_recurrence {k : ℕ} (hk : 3≤k) (s : ℝ) (n : ℕ) :
    (angularValue (n+1) k s : ℂ) * ((n:ℂ)+1) =
      ∑ j ∈ Finset.range (n+1), scaledLogCoeff k s j * (angularValue (n-j) k s:ℂ) := by
  have h := normalize_assembly (fun i => (scaledValue i k s:ℂ))
    (fun j => ((if k≤j+1 then cycleKernel (j+1) s else 0:ℝ):ℂ)) (‖pole s 0‖:ℂ) n
    (by
      have h := congrArg Complex.ofReal (scaled_assembly k n (by omega) s)
      simpa only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast] using h)
  simpa [angularValue,scaledLogCoeff] using h

private theorem poleProduct_const (k : ℕ) (s : ℝ) (T : Finset ℤ) :
    PowerSeries.coeff 0 (poleProduct k s T) = 1 := by
  classical
  rw [PowerSeries.coeff_zero_eq_constantCoeff,poleProduct,map_prod]
  apply Finset.prod_eq_one
  intro d hd
  rw [←PowerSeries.coeff_zero_eq_constantCoeff,cycleFactor,PowerSeries.coeff_mk]
  simp [cycleProbability,realE,empty_row]

/-- Each coefficient of the finite pole products converges, over all finite
parts of the odd pole lattice, to the normalized permutation enumerator.
The order, the restriction, and the real coordinate are all arbitrary. -/
theorem poleProduct_coeff_tendsto {k : ℕ} (hk : 3≤k) {s : ℝ} (hs : 0≤s) (m : ℕ) :
    Tendsto (fun T : Finset ℤ => PowerSeries.coeff m (poleProduct k s T))
      atTop (𝓝 (angularValue m k s : ℂ)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [poleProduct_const,angularValue,scaledValue,realE,empty_row]
    | succ n =>
      have fn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have eqFinite (T : Finset ℤ) := (eq_div_iff fn).mpr (poleProduct_recurrence k hk s T n)
      have eqLimit := (eq_div_iff fn).mpr (angularValue_recurrence hk s n)
      simp_rw [eqFinite]
      rw [eqLimit]
      apply Filter.Tendsto.div_const
      apply tendsto_finset_sum
      intro j hj
      exact Filter.Tendsto.mul (scaledLogCoeff_hasSum hk hs j) (ih (n-j) (by omega))

/-- The sum of the normalized single-cycle pole contributions of order `m`. -/
def polePowerSum (s : ℝ) (m : ℕ) : ℂ :=
  ∑' d : ℤ, ((‖pole s 0‖:ℂ)/pole s d)^m

private theorem scaledLogCoeff_eq_polePowerSum {k j : ℕ} (hk : 3≤k) (hj : k≤j+1)
    {s : ℝ} (hs : 0≤s) : scaledLogCoeff k s j = polePowerSum s (j+1) := by
  simpa [polePowerSum,hj] using (scaledLogCoeff_hasSum hk hs j).tsum_eq.symm

theorem angularValue_short {m k : ℕ} (hm : 0<m) (h : m<k) (s : ℝ) :
    angularValue m k s = 0 := by simp [angularValue,scaledValue,realE,no_short_row hm h]

theorem angularValue_empty (k : ℕ) (s : ℝ) : angularValue 0 k s = 1 := by
  simp [angularValue,scaledValue,realE,empty_row]

/-- Normalized distinguished-cycle assembly in odd-pole power sums. -/
theorem angular_pole_recurrence {k : ℕ} (hk : 3≤k) {s : ℝ} (hs : 0≤s) (n : ℕ) :
    (angularValue (n+1) k s:ℂ)*((n:ℂ)+1) =
      ∑ j ∈ Finset.range (n+1), (if k≤j+1 then polePowerSum s (j+1) else 0) *
        (angularValue (n-j) k s:ℂ) := by
  rw [angularValue_recurrence hk]
  apply Finset.sum_congr rfl
  intro j _
  by_cases good : k≤j+1
  · simp [good,scaledLogCoeff_eq_polePowerSum hk good hs]
  · simp [good,scaledLogCoeff]

/-- Below the first two-cycle size, only the pole power sum remains. -/
theorem angular_single_cycle {k m : ℕ} (hk : 3≤k) (hm : k≤m) (h : m<2*k)
    {s : ℝ} (hs : 0≤s) :
    (m:ℂ)*(angularValue m k s:ℂ) = polePowerSum s m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  rw [Nat.cast_succ,mul_comm,angularValue_recurrence hk]
  rw [Finset.sum_eq_single n]
  · simp [scaledLogCoeff_eq_polePowerSum hk hm hs,angularValue_empty]
  · intro j hj jne
    have jlt := Finset.mem_range.mp hj
    by_cases good : k≤j+1
    · simp [angularValue_short (by omega : 0<n-j) (by omega : n-j<k)]
    · simp [scaledLogCoeff,good]
  · simp

/-- The first row admitting two cycles has exactly the quadratic correction
from two cycles of length `k` in addition to the single-cycle pole sum. -/
theorem angular_two_cycle_transition {k : ℕ} (hk : 3≤k) {s : ℝ} (hs : 0≤s) :
    (2*(k:ℂ))*(angularValue (2*k) k s:ℂ) =
      polePowerSum s (2*k) + polePowerSum s k ^ 2/(k:ℂ) := by
  let n := 2*k-1
  have hn : n+1=2*k := by dsimp [n]; omega
  have kk : k-1+1=k := by omega
  have kn : n-(k-1)=k := by dsimp [n]; omega
  have kn' : k-1≠n := by dsimp [n]; omega
  have castn : (n:ℂ)+1=2*(k:ℂ) := by exact_mod_cast hn
  rw [←castn,←hn,mul_comm,angularValue_recurrence hk]
  let term := fun j => scaledLogCoeff k s j * (angularValue (n-j) k s:ℂ)
  change ∑ j ∈ Finset.range (n+1), term j = _
  have mem : n∈Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  rw [←Finset.sum_erase_add _ _ mem,Finset.sum_eq_single (k-1)]
  · have pos : k≤(k-1)+1 := by omega
    have klt : k≤n+1 := by dsimp [n]; omega
    have one := angular_single_cycle hk (le_refl k) (by omega : k<2*k) hs
    have knz : (k:ℂ)≠0 := by exact_mod_cast (by omega : k≠0)
    simp only [term,kn,Nat.sub_self,angularValue_empty,Complex.ofReal_one,mul_one,
      scaledLogCoeff_eq_polePowerSum hk pos hs,scaledLogCoeff_eq_polePowerSum hk klt hs,kk]
    field_simp [knz]
    linear_combination polePowerSum s k * one
  · intro j hj jne
    have je := Finset.mem_erase.mp hj
    have jlt := Finset.mem_range.mp je.2
    by_cases good : k≤j+1
    · have hp : 0<n-j := by omega
      have hshort : n-j<k := by dsimp [n] at *; omega
      simp [term,angularValue_short hp hshort]
    · simp [term,scaledLogCoeff,good]
  · simp [kn',Finset.mem_range.mpr (show k-1<n+1 by dsimp [n]; omega)]

end LongCycle
