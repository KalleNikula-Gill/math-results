import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Explicit cyclic mask, positive weak cover and proper-tiling obstruction.
Represent a cyclic point by its canonical residue. A list permutation of all residues
is precisely a proper tiling: the expanded translated tiles hit every residue once. -/
namespace PDWeakTiling
abbrev G := Fin 2700

def mask (second : Bool) : List Nat := do
  let i ← List.range 2
  let j ← List.range 3
  let k ← List.range 5
  return (if second then 450*i + 300*j + 576*k else 225*i + 100*j + 2880*k) % 900

def E : List G :=
  ((mask false).map (fun a => Fin.ofNat 2700 (3*a))) ++
  ((mask false).map (fun a => Fin.ofNat 2700 (3*a+1))) ++
  ((mask true).map (fun b => Fin.ofNat 2700 (3*b+2)))

open Polynomial

noncomputable def maskPoly : ℤ[X] := (E.map fun x => (X : ℤ[X]) ^ x.val).sum
def evalMask (z : Int) : Int := (E.map fun x => z ^ x.val).sum

theorem eval_mask (z : Int) : maskPoly.eval z = evalMask z := by
  unfold maskPoly evalMask
  induction E with
  | nil => simp
  | cons _ _ ih => simp [ih]

theorem evenPrimesExcluded (j : Nat) : ¬ (90^(2^j)+1 : Int) ∣ evalMask 90 := by
  by_cases h : j < 12
  · have low : ∀ i : Fin 12, ¬ (90^(2^i.val)+1 : Int) ∣ evalMask 90 := by native_decide
    exact low ⟨j,h⟩
  · have hsmall : evalMask 90 < (90^4096 : Int) := by native_decide
    have hp : 0 < evalMask 90 := by native_decide
    have hge : 4096 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ j)
    have hgt : (90^4096 : Int) ≤ 90^(2^j) := pow_le_pow_right₀ (by decide) hge
    intro hd
    have := Int.le_of_dvd hp hd
    omega

theorem no_dyadic_factor (j : Nat) :
    ¬ ((X : ℤ[X]) ^ (2^j) + 1) ∣ maskPoly := by
  rintro ⟨q,hq⟩
  apply evenPrimesExcluded j
  refine ⟨q.eval 90, ?_⟩
  rw [← eval_mask, hq]
  simp

theorem mask_at_one : maskPoly.eval 1 = 90 := by
  rw [eval_mask]
  native_decide


/-- Explicit polynomial Φ_(p^(j+1)) for prime p. -/
noncomputable def primePowerFactor (p j : Nat) : ℤ[X] :=
  ∑ k ∈ Finset.range p, X^(k*p^j)

theorem twoFactor (j : Nat) : primePowerFactor 2 j = (X : ℤ[X])^(2^j)+1 := by
  simp [primePowerFactor, Finset.sum_range_succ, add_comm]

theorem factor_at_one (p j : Nat) : (primePowerFactor p j).eval 1 = p := by
  simp [primePowerFactor, eval_finset_sum]

/-- No product of the primes of *any* list of prime-power factors can give |E|.
In particular the list of all distinct prime-power divisors cannot satisfy (T1). -/
theorem failure_T1 (L : List (Nat × Nat))
    (h : ∀ a ∈ L, Nat.Prime a.1 ∧ primePowerFactor a.1 a.2 ∣ maskPoly) :
    maskPoly.eval 1 ≠ ((L.map Prod.fst).prod : Nat) := by
  have oddprod : Odd (L.map Prod.fst).prod := by
    induction L with
    | nil => exact ⟨0, by decide⟩
    | cons a L ih =>
      have ha := h a (.head L)
      have hn : a.1 ≠ 2 := by
        intro he
        apply no_dyadic_factor a.2
        simpa [he, twoFactor] using ha.2
      have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      exact (ha.1.odd_of_ne_two hn).mul ht
  rw [mask_at_one]
  obtain ⟨n,hn⟩ := oddprod
  omega

#print axioms failure_T1
end PDWeakTiling
