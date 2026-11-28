import LongCycle.PhaseDerivative
import LongCycle.CycleAssembly
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
namespace LongCycle
open Polynomial
open scoped BigOperators ContDiff

def truncatedCycles (k : ℕ) (s : ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range k, if j=0 then 0 else monomial j (cycleKernel j s/(j.factorial:ℝ))

def exponentialGenerator (k : ℕ) (s z : ℝ) :=
  (1+Real.exp (-s))*Real.exp (-((truncatedCycles k s).eval z))/(1+Real.exp (z-s))

def generatorLogDeriv (k : ℕ) (s z : ℝ) :=
  cycleKernel 1 (s-z)-(truncatedCycles k s).derivative.eval z

theorem scaled_assembly (k n : ℕ) (hk : 2≤k) (s : ℝ) :
    scaledValue (n+1) k s = ∑ j ∈ Finset.range (n+1),
      (n.choose j:ℝ)*(if k≤j+1 then cycleKernel (j+1) s else 0)*scaledValue (n-j) k s := by
  let t := negativeCoordinate s
  have h := congrArg (fun p : ℤ[X] => (p.map (Int.castRingHom ℝ)).eval t)
    (distinguished_cycle_recurrence n k hk)
  simp only [Polynomial.map_sum,eval_finset_sum,Polynomial.map_mul,Polynomial.map_C,
    eval_mul,eval_C,Int.coe_castRingHom,Int.cast_natCast] at h
  rw [Finset.sum_filter,Finset.sum_range_succ'] at h
  simp only [if_neg (by omega : ¬k≤0),add_zero,Nat.add_sub_cancel,Nat.add_sub_add_right] at h
  change (realE (n+1) k).eval t/(1-t)^(n+1)=_
  rw [show (realE (n+1) k).eval t = _ from h, div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases good : k≤j+1
  · rw [if_pos good,if_pos good,cycleKernel,if_neg (by omega : j+1≠1)]
    change ((n.choose j:ℝ)*(realE (j+1) (j+1)).eval t*(realE (n-j) k).eval t)*_ = (n.choose j:ℝ)*((realE (j+1) (j+1)).eval t/(1-t)^(j+1))*((realE (n-j) k).eval t/(1-t)^(n-j))
    rw [show (1-t)^(n+1)=(1-t)^(j+1)*(1-t)^(n-j) by rw [←pow_add]; congr 1; have := Finset.mem_range.mp hj; omega]
    simp only [div_eq_mul_inv,mul_inv_rev]; ring
  · simp [good]

theorem iterated_product (f g : ℝ→ℝ) (hf : ∀ l : ℕ, ContDiff ℝ l f) (hg : ∀ l : ℕ, ContDiff ℝ l g) (n : ℕ) :
    iteratedDeriv n (fun z => f z*g z) = fun z =>
      ∑ j ∈ Finset.range (n+1), (n.choose j:ℝ)*(iteratedDeriv j f z*iteratedDeriv (n-j) g z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext z
    rw [iteratedDeriv_succ,ih]
    have hD (u : ℝ→ℝ) (hu : ∀ l : ℕ, ContDiff ℝ l u) (a : ℕ) :
        HasDerivAt (iteratedDeriv a u) (iteratedDeriv (a+1) u z) z := by
      rw [iteratedDeriv_succ]; exact ((hu (a+1)).differentiable_iteratedDeriv' a z).hasDerivAt
    rw [(HasDerivAt.fun_sum (fun (j : ℕ) (_ : j∈Finset.range (n+1)) =>
      ((hD _ hf j).fun_mul (hD _ hg (n-j))).const_mul (n.choose j:ℝ))).deriv]
    rw [Finset.sum_choose_succ_mul (fun i j => iteratedDeriv i f z * iteratedDeriv j g z) n,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show n+1-j=n-j+1 by have := Finset.mem_range.mp hj; omega]
    ring

theorem iterated_cycle (s : ℝ) (a j : ℕ) (ha : 0<a) :
    iteratedDeriv j (fun z => cycleKernel a (s-z)) = fun z => cycleKernel (a+j) (s-z) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]; funext z
    have h := (cycleKernel_deriv (by omega : 0<a+j) (s-z)).comp z
      ((hasDerivAt_const z s).sub (hasDerivAt_id z))
    simpa using h.deriv

theorem iterated_poly (p : ℝ[X]) (n : ℕ) :
    iteratedDeriv n (fun z => p.eval z) = fun z => (Polynomial.derivative^[n] p).eval z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']; funext z; exact (Polynomial.deriv (Polynomial.derivative^[n] p))

theorem truncated_coeff (k j : ℕ) (s : ℝ) :
    (truncatedCycles k s).coeff (j+1) = if j+1<k then cycleKernel (j+1) s/((j+1).factorial:ℝ) else 0 := by
  simp only [truncatedCycles,finset_sum_coeff]
  have h (i : ℕ) : coeff (if i=0 then (0:ℝ[X]) else monomial i (cycleKernel i s/(i.factorial:ℝ))) (j+1) =
      if i=j+1 then cycleKernel (j+1) s/((j+1).factorial:ℝ) else 0 := by
    by_cases zero : i=0
    · subst i; simp
    · by_cases eq : i=j+1 <;> simp [zero,eq,coeff_monomial]
  simp_rw [h]
  simp

theorem poly_eval_contDiff (p : ℝ[X]) (j : ℕ) : ContDiff ℝ j (fun z => p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n c => simpa only [eval_monomial] using ((contDiff_const (c:=c)).mul ((contDiff_id (𝕜:=ℝ)).pow n))

theorem generator_log_coeff (k j : ℕ) (s : ℝ) :
    iteratedDeriv j (generatorLogDeriv k s) 0 =
      if k≤j+1 then cycleKernel (j+1) s else 0 := by
  let p := truncatedCycles k s
  have hf : ContDiff ℝ j (fun z => cycleKernel 1 (s-z)) := by
    simp only [cycleKernel,if_true,negativeCoordinate,sub_neg_eq_add]
    fun_prop (disch := first | positivity | intro z; positivity)
  have hp := poly_eval_contDiff p.derivative j
  change iteratedDeriv j ((fun z => cycleKernel 1 (s-z))-(fun x => p.derivative.eval x)) 0 = _
  rw [iteratedDeriv_sub hf.contDiffAt hp.contDiffAt,
    iterated_cycle _ _ _ (by omega),iterated_poly]
  change cycleKernel (1+j) (s-0) - (Polynomial.derivative^[j] p.derivative).eval 0 = _
  rw [←coeff_zero_eq_eval_zero,coeff_iterate_derivative,
    zero_add,Nat.descFactorial_self,nsmul_eq_mul,coeff_derivative]
  dsimp [p]
  rw [truncated_coeff]
  simp only [sub_zero,Nat.one_add]
  by_cases h : k≤j+1
  · simp [h,show ¬j+1<k by omega]
  · simp [h,show j+1<k by omega,Nat.factorial_succ,field]

theorem generator_deriv (k : ℕ) (s : ℝ) :
    deriv (exponentialGenerator k s) = fun z => generatorLogDeriv k s z * exponentialGenerator k s z := by
  funext z
  let p := truncatedCycles k s
  let b := Real.exp (z-s)
  have ppos : 0<1+b := by dsimp [b]; positivity
  have hexp := (Real.hasDerivAt_exp (-p.eval z)).comp z (p.hasDerivAt z).neg
  have hbot := (hasDerivAt_const z (1:ℝ)).add
    ((Real.hasDerivAt_exp (z-s)).comp z ((hasDerivAt_id z).sub_const s))
  have h := ((hexp.const_mul (1+Real.exp (-s))).div hbot ppos.ne').deriv
  change deriv (exponentialGenerator k s) z = _
  convert h using 1
  simp [generatorLogDeriv,exponentialGenerator,cycleKernel,negativeCoordinate,neg_sub,p,div_eq_mul_inv]
  field_simp
  ring

/-- All Taylor derivatives at the origin of the explicit generating function
agree with the scaled original permutation sums. -/
theorem exponentialGenerator_coeff (k n : ℕ) (hk : 2≤k) (s : ℝ) :
    iteratedDeriv n (exponentialGenerator k s) 0 = scaledValue n k s := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [exponentialGenerator,scaledValue,realE,empty_row,truncatedCycles,eval_finset_sum,
        apply_ite,show 1+Real.exp (-s) ≠ 0 by positivity]
      apply Finset.sum_eq_zero; intro i _; split
      · rfl
      · rename_i h; simp [zero_pow h]
    | succ n =>
      rw [iteratedDeriv_succ',generator_deriv,iterated_product,scaled_assembly k n hk s]
      · apply Finset.sum_congr rfl; intro j hj
        rw [generator_log_coeff,ih _ (by omega : n-j<n+1)]
        ring
      · intro l; have pp := poly_eval_contDiff (truncatedCycles k s).derivative l
        unfold generatorLogDeriv
        apply ContDiff.sub _ pp
        simp only [cycleKernel,negativeCoordinate,if_true,sub_neg_eq_add]
        fun_prop (disch := first | positivity | intro z; positivity)
      · intro l; have pp := poly_eval_contDiff (truncatedCycles k s) l
        unfold exponentialGenerator
        fun_prop (disch := first | positivity | intro z; positivity)

end LongCycle
