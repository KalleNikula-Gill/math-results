import LongCycle.Counts
import LongCycle.Orders
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.ComputeDegree

noncomputable section
open Polynomial
namespace LongCycle

def natPoly : List ℕ → ℝ[X]
  | [] => 0
  | c :: p => C (c:ℝ) + X * natPoly p

theorem natPoly_coeff (xs : List ℕ) (d : ℕ) : (natPoly xs).coeff d = (xs[d]?.getD 0 : ℕ) := by
  induction xs generalizing d with
  | nil => simp [natPoly]
  | cons c xs ih =>
    cases d with
    | zero => simp [natPoly]
    | succ d => simp [natPoly, coeff_X_mul, ih]

theorem realE_eq_counts (n k : ℕ) : realE n k = natPoly (counts n k) := by
  ext d
  simp [realE, coeff_E, natPoly_coeff, counts_get]

theorem divX_natPoly (c : ℕ) (p : List ℕ) : (natPoly (c::p)).divX = natPoly p := by
  ext d
  simp [coeff_divX, natPoly_coeff]

/-- The count uses every permutation of the specified size. -/
theorem direct_counts_6_7 :
    counts 6 3 = [0,1,36,86,36,1,0] ∧ counts 7 3 = [0,1,92,477,477,92,1,0] := by
  native_decide

theorem explicit_first_overlap_strict :
    StrictNegativePair (natPoly [1,36,86,36,1,0]) (natPoly [1,92,477,477,92,1,0]) 4 := by
  let l : Fin 4 → ℝ := ![-40,-3,-6/10,-4/100]
  let u : Fin 4 → ℝ := ![-30,-2,-4/10,-2/100]
  let L : Fin 5 → ℝ := ![-90,-5,-11/10,-3/10,-2/100]
  let U : Fin 5 → ℝ := ![-80,-4,-9/10,-2/10,-1/100]
  apply strictPair_from_gaps (l:=l) (u:=u) (L:=L) (U:=U)
  · intro h
    have := congrArg (fun p : ℝ[X] => p.coeff 0) h
    norm_num [natPoly_coeff] at this
  · intro h
    have := congrArg (fun p : ℝ[X] => p.coeff 0) h
    norm_num [natPoly_coeff] at this
  · simp only [natPoly]; norm_num; compute_degree!
  · simp only [natPoly]; norm_num; compute_degree!
  · intro i; fin_cases i <;> norm_num [l,u]
  · intro j; fin_cases j <;> norm_num [L,U]
  · intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [l,u] at *
  · intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [L,U] at *
  · intro j; fin_cases j <;> norm_num [U]
  · intro i
    fin_cases i
    · change (-80:ℝ) ≤ -40 ∧ (-30:ℝ) ≤ -5
      norm_num
    · change (-4:ℝ) ≤ -3 ∧ (-2:ℝ) ≤ -11/10
      norm_num
    · change (-9/10:ℝ) ≤ -6/10 ∧ (-4/10:ℝ) ≤ -3/10
      norm_num
    · change (-2/10:ℝ) ≤ -4/100 ∧ (-2/100:ℝ) ≤ -2/100
      norm_num
  · intro i; fin_cases i <;> norm_num [l,u,natPoly]
  · intro j; fin_cases j <;> norm_num [L,U,natPoly]

end LongCycle
