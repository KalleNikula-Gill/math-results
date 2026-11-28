import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divisibility in period-two subprime recurrences

KalleNikula-Gill/math-results at 33dd2566f732f93bb9da36356af17d069bc9d266,
results/subprime-two-cycles/PROOF.md and SECOND-DERIVATION.md.
-/

namespace SubprimeTwoCycles

/-- The least prime factor of `|z|` if composite, and 1 otherwise.
    In particular, this is 1 on 0, ±1, and signed primes. -/
def factor (z : ℤ) : ℕ :=
  if 2 ≤ z.natAbs ∧ ¬z.natAbs.Prime then z.natAbs.minFac else 1

/-- The signed subprime map. Division is always exact. -/
def subprime (z : ℤ) : ℤ := z / (factor z : ℤ)

/-- Step on two consecutive terms of the recurrence. -/
def step (c₁ c₂ : ℤ) (xy : ℤ × ℤ) : ℤ × ℤ :=
  (xy.2, subprime (c₁ * xy.2 + c₂ * xy.1))

/-- A two-step return which is not a fixed point. -/
def ExactTwoCycle (c₁ c₂ x y : ℤ) : Prop :=
  step c₁ c₂ (step c₁ c₂ (x, y)) = (x, y) ∧ step c₁ c₂ (x, y) ≠ (x, y)

theorem exactTwoCycle_iff (c₁ c₂ x y : ℤ) :
    ExactTwoCycle c₁ c₂ x y ↔
      subprime (c₁ * y + c₂ * x) = x ∧
      subprime (c₁ * x + c₂ * y) = y ∧ x ≠ y := by
  constructor
  · rintro ⟨h, hnf⟩
    have hx : subprime (c₁ * y + c₂ * x) = x := congrArg Prod.fst h
    have hy : subprime (c₁ * x + c₂ * y) = y := by
      have hh := congrArg Prod.snd h
      change subprime (c₁ * subprime (c₁ * y + c₂ * x) + c₂ * y) = y at hh
      simpa only [hx] using hh
    refine ⟨hx, hy, ?_⟩
    intro he
    apply hnf
    change (y, subprime (c₁ * y + c₂ * x)) = (x, y)
    rw [hx, he]
  · rintro ⟨hx, hy, hne⟩
    constructor
    · change (subprime (c₁ * y + c₂ * x),
        subprime (c₁ * subprime (c₁ * y + c₂ * x) + c₂ * y)) = (x, y)
      rw [hx, hy]
    · intro h
      exact hne (congrArg Prod.fst h).symm

private theorem factor_pos (z : ℤ) : 0 < factor z := by
  unfold factor
  split
  · exact Nat.minFac_pos _
  · decide

private theorem factor_dvd (z : ℤ) : (factor z : ℤ) ∣ z := by
  apply Int.ofNat_dvd_left.mpr
  unfold factor
  split
  · exact Nat.minFac_dvd _
  · exact one_dvd _

theorem subprime_mul_factor (z : ℤ) : subprime z * (factor z : ℤ) = z :=
  Int.ediv_mul_cancel (factor_dvd z)

private theorem factor_le_of_divisor {n : ℕ} {x z : ℤ}
    (hn : 1 < n) (hnx : n ∣ x.natAbs)
    (hz : z = x * (factor z : ℤ)) : factor z ≤ n := by
  have hnz : n ∣ z.natAbs := by
    rw [hz, Int.natAbs_mul]
    exact dvd_mul_of_dvd_left hnx _
  unfold factor
  split
  · exact Nat.minFac_le_of_dvd (by omega) hnz
  · omega

private theorem one_lt_natAbs_of_not_dvd {a b : ℤ} (ha : a ≠ 0) (hab : ¬a ∣ b) :
    1 < a.natAbs := by
  have hp := Int.natAbs_pos.mpr ha
  by_cases h : 1 < a.natAbs
  · exact h
  have he : a.natAbs = 1 := by omega
  exfalso
  apply hab
  apply Int.natAbs_dvd_natAbs.mp
  rw [he]
  exact one_dvd _

private theorem gap_lower {a b m p q : ℤ} (hm : m ≠ 0) (hab : a.natAbs ≠ b.natAbs)
    (hpq : p - q = m * (b * b - a * a)) :
    (a.natAbs : ℤ) + (b.natAbs : ℤ) ≤ |p - q| := by
  have ha : (a.natAbs : ℤ) * (a.natAbs : ℤ) = a * a := Int.natAbs_mul_self' a
  have hb : (b.natAbs : ℤ) * (b.natAbs : ℤ) = b * b := Int.natAbs_mul_self' b
  have hg : (b.natAbs : ℤ) - (a.natAbs : ℤ) ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast hab.symm
  have hfactor : p - q = (m * ((b.natAbs : ℤ) - (a.natAbs : ℤ))) *
      ((a.natAbs : ℤ) + (b.natAbs : ℤ)) := by
    linear_combination hpq - m * hb + m * ha
  have hunit : 1 ≤ |m * ((b.natAbs : ℤ) - (a.natAbs : ℤ))| := by
    have hh := abs_pos.mpr (mul_ne_zero hm hg)
    omega
  have hsum : 0 ≤ (a.natAbs : ℤ) + (b.natAbs : ℤ) := by positivity
  have habs (u v : ℤ) : |u * v| = |u| * |v| := by
    simp only [← Int.natCast_natAbs, Int.natAbs_mul, Int.natCast_mul]
  rw [hfactor, habs, abs_of_nonneg hsum]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hunit hsum

/-- All ordered pairs returning in two steps have one term dividing the other,
including fixed points. No restriction is needed on the signed coefficient c₂. -/
theorem twoStep_divisibility {c₁ c₂ x y : ℤ} (hc : c₁ ≠ 0)
    (hx : subprime (c₁ * y + c₂ * x) = x)
    (hy : subprime (c₁ * x + c₂ * y) = y) : x ∣ y ∨ y ∣ x := by
  by_cases hx0 : x = 0
  · exact Or.inr (hx0 ▸ dvd_zero y)
  by_cases hy0 : y = 0
  · exact Or.inl (hy0 ▸ dvd_zero x)
  by_cases hxy : x ∣ y
  · exact Or.inl hxy
  by_cases hyx : y ∣ x
  · exact Or.inr hyx
  exfalso
  obtain ⟨g, a, b, hg, hab, hxa, hyb⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left y hx0)
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hg)
  have ha0 : a ≠ 0 := by
    intro h0
    apply hx0
    simpa [h0] using hxa
  have hb0 : b ≠ 0 := by
    intro h0
    apply hy0
    simpa [h0] using hyb
  have hab' : ¬a ∣ b := by
    rintro ⟨k, hk⟩
    apply hxy
    refine ⟨k, ?_⟩
    rw [hxa, hyb, hk]
    ring
  have hba' : ¬b ∣ a := by
    rintro ⟨k, hk⟩
    apply hyx
    refine ⟨k, ?_⟩
    rw [hxa, hyb, hk]
    ring
  have ha := one_lt_natAbs_of_not_dvd ha0 hab'
  have hb := one_lt_natAbs_of_not_dvd hb0 hba'
  have habNe : a.natAbs ≠ b.natAbs := by
    intro he
    have hd : a.gcd b = a.natAbs := by rw [Int.gcd_def, ← he, Nat.gcd_self]
    omega
  let p : ℕ := factor (c₁ * y + c₂ * x)
  let q : ℕ := factor (c₁ * x + c₂ * y)
  have hpx : c₁ * y + c₂ * x = x * (p : ℤ) := by
    have hmul := subprime_mul_factor (c₁ * y + c₂ * x)
    simpa only [p, hx] using hmul.symm
  have hqy : c₁ * x + c₂ * y = y * (q : ℤ) := by
    have hmul := subprime_mul_factor (c₁ * x + c₂ * y)
    simpa only [q, hy] using hmul.symm
  have hpa : c₁ * b = a * ((p : ℤ) - c₂) := by
    apply mul_right_cancel₀ hg0
    rw [hxa, hyb] at hpx
    linear_combination hpx
  have hqb : c₁ * a = b * ((q : ℤ) - c₂) := by
    apply mul_right_cancel₀ hg0
    rw [hxa, hyb] at hqy
    linear_combination hqy
  have habC : IsCoprime a b := by
    refine ⟨Int.gcdA a b, Int.gcdB a b, ?_⟩
    have hbez := Int.gcd_eq_gcd_ab a b
    rw [hab] at hbez
    simpa [mul_comm] using hbez.symm
  have hac : a ∣ c₁ := habC.dvd_of_dvd_mul_right ⟨_, hpa⟩
  have hbc : b ∣ c₁ := habC.symm.dvd_of_dvd_mul_right ⟨_, hqb⟩
  obtain ⟨m, hm⟩ := habC.mul_dvd hac hbc
  have hm0 : m ≠ 0 := by
    intro hz
    apply hc
    simpa [hz] using hm
  have hpform : (p : ℤ) - c₂ = m * (b * b) := by
    apply mul_left_cancel₀ ha0
    rw [hm] at hpa
    linear_combination -hpa
  have hqform : (q : ℤ) - c₂ = m * (a * a) := by
    apply mul_left_cancel₀ hb0
    rw [hm] at hqb
    linear_combination -hqb
  have hdiff : (p : ℤ) - (q : ℤ) = m * (b * b - a * a) := by
    linear_combination hpform - hqform
  have hpl : p ≤ a.natAbs := factor_le_of_divisor ha
    (by rw [hxa, Int.natAbs_mul]; exact dvd_mul_right _ _) hpx
  have hql : q ≤ b.natAbs := factor_le_of_divisor hb
    (by rw [hyb, Int.natAbs_mul]; exact dvd_mul_right _ _) hqy
  have hpi : 1 ≤ (p : ℤ) := by
    exact_mod_cast (factor_pos (c₁ * y + c₂ * x) : 1 ≤ p)
  have hqi : 1 ≤ (q : ℤ) := by
    exact_mod_cast (factor_pos (c₁ * x + c₂ * y) : 1 ≤ q)
  have hpUpper : (p : ℤ) ≤ a.natAbs := by exact_mod_cast hpl
  have hqUpper : (q : ℤ) ≤ b.natAbs := by exact_mod_cast hql
  have hsumA : 0 ≤ (a.natAbs : ℤ) := by positivity
  have hsumB : 0 ≤ (b.natAbs : ℤ) := by positivity
  have hsmall : |(p : ℤ) - (q : ℤ)| ≤ (a.natAbs : ℤ) + (b.natAbs : ℤ) - 1 := by
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlarge := gap_lower hm0 habNe hdiff
  linarith

theorem exactTwoCycle_divisibility {c₁ c₂ x y : ℤ} (hc : c₁ ≠ 0)
    (h : ExactTwoCycle c₁ c₂ x y) : x ∣ y ∨ y ∣ x := by
  obtain ⟨hx, hy, _⟩ := (exactTwoCycle_iff c₁ c₂ x y).mp h
  exact twoStep_divisibility hc hx hy

theorem zero_first_coefficient_counterexample :
    ExactTwoCycle 0 1 2 3 ∧ ¬ (2 : ℤ) ∣ 3 ∧ ¬ (3 : ℤ) ∣ 2 := by
  rw [exactTwoCycle_iff]
  decide

theorem zero_first_coefficient_composite_inputs_counterexample :
    ExactTwoCycle 0 2 2 3 ∧ ¬ (2 : ℤ) ∣ 3 ∧ ¬ (3 : ℤ) ∣ 2 := by
  rw [exactTwoCycle_iff]
  decide

#print axioms exactTwoCycle_divisibility
#print axioms zero_first_coefficient_counterexample
#print axioms zero_first_coefficient_composite_inputs_counterexample

end SubprimeTwoCycles
