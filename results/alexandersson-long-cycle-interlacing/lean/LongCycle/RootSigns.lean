import LongCyclePilot
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open Polynomial
open scoped BigOperators

namespace LongCycle

/-- Coefficients are in increasing degree order. -/
def ofCoeffs : List ℤ → ℝ[X]
  | [] => 0
  | c :: p => C (c : ℝ) + X * ofCoeffs p

theorem root_in_open_gap {p : ℝ[X]} {l u : ℝ} (h : l < u)
    (hs : p.eval l * p.eval u < 0) :
    ∃ x ∈ Set.Ioo l u, p.IsRoot x := by
  rcases (mul_neg_iff.mp hs) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact intermediate_value_Ioo' h.le p.differentiable.continuous.continuousOn ⟨h₂,h₁⟩
  · exact intermediate_value_Ioo h.le p.differentiable.continuous.continuousOn ⟨h₁,h₂⟩

/-- The actual sign of the normalized single-cycle insertion step at an old zero. -/
def singleStep (m : ℕ) (p : ℝ[X]) : ℝ[X] :=
  (1 + C ((m - 1 : ℕ) : ℝ) * X) * p + X * (1 - X) * p.derivative

theorem singleStep_opposite {m : ℕ} {p : ℝ[X]} {x : ℝ}
    (hx : x < 0) (hr : p.IsRoot x) (hd : p.derivative.eval x ≠ 0) :
    (singleStep m p).eval x * p.derivative.eval x < 0 := by
  change p.eval x = 0 at hr
  simp only [singleStep, eval_add, eval_mul, hr, mul_zero, zero_add, eval_X, eval_sub, eval_one]
  have hs := sq_pos_of_ne_zero hd
  have hg : 0 < 1-x := by linarith
  calc
    _ = (x*(1-x)) * (p.derivative.eval x)^2 := by ring
    _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hx hg) hs

/-- Exact relation between the pilot's cleared integer and evaluation over ℝ.
The common extra denominator makes the identity valid for the empty list. -/
theorem pilot_horner (p : List ℤ) (x : ℕ) :
    (MinimumCycle.dyadicNumerator p x : ℝ) * (MinimumCycle.den : ℝ) =
      (MinimumCycle.den : ℝ)^p.length * (ofCoeffs p).eval (-(x : ℝ)/MinimumCycle.den) := by
  let D : ℝ := MinimumCycle.den
  have hD : D ≠ 0 := by norm_num [D, MinimumCycle.den]
  induction p with
  | nil => simp [ofCoeffs, MinimumCycle.dyadicNumerator]
  | cons c p ih =>
    rw [MinimumCycle.dyadicNumerator_cons]
    push_cast
    simp only [List.length_cons, ofCoeffs, eval_add, eval_C, eval_mul, eval_X, pow_succ]
    change ((c:ℝ) * D^p.length - (x:ℝ) * (MinimumCycle.dyadicNumerator p x : ℝ)) * D =
      D^p.length * D * ((c:ℝ) + (-(x:ℝ)/D) * (ofCoeffs p).eval (-(x:ℝ)/D))
    change (MinimumCycle.dyadicNumerator p x : ℝ) * D =
      D^p.length * (ofCoeffs p).eval (-(x:ℝ)/D) at ih
    let t : ℝ := -(x:ℝ)/D
    let y := (ofCoeffs p).eval t
    have ht : D * t = -(x:ℝ) := by dsimp [t]; field_simp
    change (MinimumCycle.dyadicNumerator p x : ℝ) * D = D^p.length * y at ih
    change ((c:ℝ) * D^p.length - (x:ℝ) * (MinimumCycle.dyadicNumerator p x : ℝ)) * D =
      D^p.length * D * ((c:ℝ) + t*y)
    calc
      _ = D^p.length * D * (c:ℝ) - (x:ℝ)*((MinimumCycle.dyadicNumerator p x : ℝ)*D) := by ring
      _ = D^p.length * D * (c:ℝ) + (D^p.length*y)*(D*t) := by rw [ih,ht]; ring
      _ = _ := by ring

/-- Every accepted pilot bracket contains an actual real root at t = -x/D. -/
theorem pilot_root {p : List ℤ} {l u : ℕ} (hb : MinimumCycle.rootBracket p l u) :
    ∃ z ∈ Set.Icc (-(u:ℝ)/MinimumCycle.den) (-(l:ℝ)/MinimumCycle.den),
      (ofCoeffs p).IsRoot z := by
  let D : ℝ := MinimumCycle.den
  have hD : 0 < D := by norm_num [D, MinimumCycle.den]
  obtain ⟨_, _, hb⟩ := hb
  rcases hb with ⟨hlu, hs⟩ | ⟨rfl, hz⟩
  · have h₁ := pilot_horner p u
    have h₂ := pilot_horner p l
    let v (j:ℕ) := (ofCoeffs p).eval (-(j:ℝ)/D)
    change _ * D = D^p.length * v u at h₁
    change _ * D = D^p.length * v l at h₂
    have hcast : (MinimumCycle.dyadicNumerator p l : ℝ) * (MinimumCycle.dyadicNumerator p u : ℝ) < 0 := by exact_mod_cast hs
    have hsign : (D^p.length * D^p.length) * (v u * v l) < 0 := by
      calc
        _ = (D^p.length * v l) * (D^p.length * v u) := by ring
        _ = _ := by rw [← h₁, ← h₂]
        _ = ((MinimumCycle.dyadicNumerator p l : ℝ) * (MinimumCycle.dyadicNumerator p u : ℝ))*(D*D) := by ring
        _ < 0 := mul_neg_of_neg_of_pos hcast (mul_pos hD hD)
    have hval : v u * v l < 0 := by
      by_contra! hv
      exact (not_lt_of_ge (mul_nonneg (mul_self_nonneg (D^p.length)) hv)) hsign
    obtain ⟨z,hz,hr⟩ := root_in_open_gap (p := ofCoeffs p)
      (div_lt_div_of_pos_right (neg_lt_neg (Nat.cast_lt.mpr hlu)) hD) hval
    exact ⟨z,⟨hz.1.le,hz.2.le⟩,hr⟩
  · refine ⟨_,⟨le_rfl,le_rfl⟩,?_⟩
    have h := pilot_horner p l
    rw [hz] at h
    simpa [D, hD.ne', MinimumCycle.den] using h.symm

end LongCycle
