import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
/-! Exact degree-40 scalar certificate; the geometric and integration steps are not assumed
as axioms and are not conclusions of this file. -/
namespace Sausage
set_option maxHeartbeats 10000000
set_option maxRecDepth 100000

def moment (d i j : ℕ) : ℚ := ((d-i : ℕ) : ℚ) / (d-i+2*j : ℕ)

/-- Compute E[(a+bY)^j] given the raw moments m of Y. -/
def shift (a b : ℚ) (m : ℕ → ℚ) (j : ℕ) : ℚ :=
  ((List.range (j+1)).map fun i =>
    (Nat.fast_choose j i : ℚ) * a^(j-i) * b^i * m i).sum

/-- The three columns correspond to the three squared-radius increments (X-1). -/
def incMoment (d : ℕ) (k : Fin 3) (j : ℕ) : ℚ :=
  moment d 1 j * (match k.val with
    | 0 => (1/2 : ℚ)^j
    | 1 => shift (1/3) (4/15) (moment d 2) j
    | _ => shift (1/3) 1 (fun i => moment d 2 i * shift (1/6) (1/10) (moment d 3) i) j)

def coeff (d : ℕ) : ℕ → ℚ
  | 0 => 1
  | j+1 => -coeff d j * (d+2*j : ℕ) / (2*(j+1) : ℕ)

/-- Values below five are unused. -/
def tBound : ℕ → ℚ
  | 0 | 1 | 2 | 3 | 4 => 0
  | 5 => 15/8
  | 6 => 32/15
  | n+7 => tBound (n+5) * (n+7 : ℕ) / (n+6 : ℕ)

def slack (d : ℕ) (k : Fin 3) : ℚ :=
  1 - tBound d * ((List.range 41).map fun j => coeff d j * incMoment d k j).sum

def table : List (List ℕ) :=
  [[51586,39579,7222],[110321,119096,85357],[249601,275256,244997],
   [313119,353929,325219],[431232,479580,455333],[486796,543568,521498],
   [579899,637050,618971]]

/-- Every claimed floor entry is certified by an exact two-sided rational inequality. -/
theorem exact_table : ∀ r : Fin 7, ∀ k : Fin 3,
    let x := 1000000 * slack (5+r.val) k
    let n : ℚ := (table[r.val]![k.val]! : ℕ)
    n ≤ x ∧ x < n+1 := by decide +kernel

theorem least_table_entry : ∀ r : Fin 7, ∀ k : Fin 3, 7222 ≤ table[r.val]![k.val]! := by decide

theorem strict_base (r : Fin 7) (k : Fin 3) : 0 < slack (5+r.val) k := by
  have h := (exact_table r k).1
  have hn : (7222 : ℚ) ≤ (table[r.val]![k.val]! : ℕ) := by exact_mod_cast least_table_entry r k
  linarith

/-- Arithmetic part of the parity propagation, valid over any ordered field. -/
theorem propagation_factor {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d w : F} (hd : 10 ≤ d) (hw : 1/3 ≤ w) :
    (d+2) / ((d-1)*(1+w)) ≤ 1 := by
  have h1 : 0 < d-1 := by linarith
  have h2 : 0 < 1+w := by linarith
  apply (div_le_iff₀ (mul_pos h1 h2)).2
  nlinarith [mul_nonneg h1.le (sub_nonneg.mpr hw)]

/-- Base cases plus a two-step monotonicity inequality imply strictness for every d≥5. -/
theorem parity_extension {F : Type*} [Preorder F] {b : F} {v : ℕ → F}
    (base : ∀ r : Fin 7, v (5+r.val) < b)
    (step : ∀ d, 10 ≤ d → v (d+2) ≤ v d) (d : ℕ) (hd : 5 ≤ d) : v d < b := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d < 12
    · simpa [Nat.add_sub_of_le hd] using base ⟨d-5, by omega⟩
    · have h' := step (d-2) (by omega)
      have hs : d-2+2 = d := by omega
      rw [hs] at h'
      exact lt_of_le_of_lt h' (ih (d-2) (by omega) (by omega))

#print axioms exact_table
#print axioms least_table_entry
#print axioms strict_base
#print axioms propagation_factor
#print axioms parity_extension
end Sausage
