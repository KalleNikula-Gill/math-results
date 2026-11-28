import LongCycle.Small
import LongCycle.Single
import LongCycle.Shape

noncomputable section
namespace LongCycle
open Polynomial

def integerPoly : List ℕ → ℤ[X]
  | [] => 0
  | c :: xs => C (c:ℤ) + X*integerPoly xs

theorem integerPoly_map (xs : List ℕ) :
    (integerPoly xs).map (Int.castRingHom ℝ) = natPoly xs := by
  induction xs with
  | nil => simp [integerPoly,natPoly]
  | cons c xs ih => simp [integerPoly,natPoly,ih]

theorem three_cycle : E 3 3 = integerPoly [0,1,1,0] := by
  obtain ⟨h0,h1,h2,hd⟩ := edge_coefficients (n:=2) (k:=3) (by decide) (by decide)
  have hp : integerPoly [0,1,1,0] = X+X^2 := by simp [integerPoly]; ring
  rw [hp]
  change (E 3 3).natDegree = 2 at hd
  ext i
  rcases i with _ | _ | _ | j
  · simpa using h0
  · simpa [coeff_X_pow] using h1
  · simpa [coeff_X_pow,coeff_X] using h2
  · rw [coeff_eq_zero_of_natDegree_lt (p:=E 3 3) (by omega)]
    simp [coeff_X_pow,coeff_X]

theorem row4 : E 4 3 = integerPoly [0,1,4,1,0] := by
  rw [insertion_recurrence 3 3 (by decide),show 3+1-3 = 1 from rfl,three_cycle]
  simp only [no_short_row (k:=3) (n:=1) (by decide) (by decide)]
  norm_num [integerPoly,derivative_add,derivative_mul]
  ring

theorem row5 : E 5 3 = integerPoly [0,1,11,11,1,0] := by
  rw [insertion_recurrence 4 3 (by decide),show 4+1-3 = 2 from rfl,row4]
  simp only [no_short_row (k:=3) (n:=2) (by decide) (by decide),three_cycle]
  norm_num [integerPoly,derivative_add,derivative_mul]
  ring

theorem row6 : E 6 3 = integerPoly [0,1,36,86,36,1,0] := by
  rw [insertion_recurrence 5 3 (by decide),show 5+1-3 = 3 from rfl,row5]
  simp only [three_cycle, show Nat.choose 5 2 = 10 from rfl]
  norm_num [integerPoly,derivative_add,derivative_mul]
  ring

theorem row7 : E 7 3 = integerPoly [0,1,92,477,477,92,1,0] := by
  rw [insertion_recurrence 6 3 (by decide),show 6+1-3 = 4 from rfl,row6]
  simp only [row4,three_cycle, show Nat.choose 6 2 = 15 from rfl]
  norm_num [integerPoly,derivative_add,derivative_mul]
  ring

/-- The first overlapping pair, obtained from the permutation recurrence and
deductive real-root counting. No native computation is used in the proof. -/
theorem first_overlap_strict : StrictNegativePair (normalizedE 6 3) (normalizedE 7 3) 4 := by
  simpa only [normalizedE,realE,row6,row7,integerPoly_map,divX_natPoly]
    using explicit_first_overlap_strict

end LongCycle
