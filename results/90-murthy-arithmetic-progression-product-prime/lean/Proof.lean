import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
set_option maxHeartbeats 0
namespace ProgressionMinimum

def bulk (a d : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => bulk a d n*(a+n*d)
def value (n a d : ℕ) : ℕ := d + bulk a d n

theorem bulk_mono (n a b d e : ℕ) (hab : a ≤ b) (hde : d ≤ e) :
    bulk a d n ≤ bulk b e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [bulk]
    exact Nat.mul_le_mul ih (Nat.add_le_add hab (Nat.mul_le_mul_left n hde))

theorem value_mono (n a b d e : ℕ) (hab : a ≤ b) (hde : d ≤ e) :
    value n a d ≤ value n b e := Nat.add_le_add hde (bulk_mono n a b d e hab hde)

private theorem not_prime_product (a b : ℕ) (ha : 1 < a) (hb : 1 < b) :
    ¬ (a*b).Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp (show a ∣ a*b from ⟨b,rfl⟩) with h | h
  · omega
  · have : a*1 = a*b := by simpa using h
    have hb' := Nat.eq_of_mul_eq_mul_left (by omega : 0<a) this
    omega

theorem minimum_step_two :
    value 12 1 2 = 316234143227 ∧ (value 12 1 2).Prime ∧
    ∀ a d : ℕ, 0<a → 0<d → (value 12 a d).Prime →
      value 12 1 2 ≤ value 12 a d ∧ (value 12 a d = value 12 1 2 → a=1 ∧ d=2) := by
  refine ⟨by decide, by native_decide, ?_⟩
  intro a d ha hd hp
  have stop3 : value 12 1 2 < value 12 1 3 := by decide
  have stop2 : value 12 1 2 < value 12 2 2 := by decide
  have stop1 : value 12 1 2 < value 12 5 1 := by decide
  have key : (value 12 1 2 < value 12 a d) ∨ (a=1 ∧ d=2) := by
    by_cases hd3 : 3 ≤ d
    · exact Or.inl (lt_of_lt_of_le stop3 (value_mono 12 1 a 3 d ha hd3))
    by_cases hd2 : d=2
    · subst d
      by_cases he : a=1
      · exact Or.inr ⟨he,rfl⟩
      exact Or.inl (lt_of_lt_of_le stop2 (value_mono 12 2 a 2 2 (by omega) (by omega)))
    have hd1 : d = 1 := by omega
    subst d
    by_cases ha5 : 5 ≤ a
    · exact Or.inl (lt_of_lt_of_le stop1 (value_mono 12 5 a 1 1 ha5 (by omega)))
    exfalso
    interval_cases a
    · have hc : value 12 1 1 = 169*2834329 := by decide
      rw [hc] at hp
      exact not_prime_product _ _ (by decide) (by decide) hp
    · have hc : value 12 2 1 = 83*75024347 := by decide
      rw [hc] at hp
      exact not_prime_product _ _ (by decide) (by decide) hp
    · have hc : value 12 3 1 = 31*1406101471 := by decide
      rw [hc] at hp
      exact not_prime_product _ _ (by decide) (by decide) hp
    · have hc : value 12 4 1 = 32009*6808889 := by decide
      rw [hc] at hp
      exact not_prime_product _ _ (by decide) (by decide) hp
  rcases key with key | ⟨rfl,rfl⟩
  · exact ⟨key.le, fun h => False.elim (ne_of_gt key h)⟩
  · exact ⟨le_rfl, fun _ => ⟨rfl,rfl⟩⟩

#print axioms minimum_step_two
end ProgressionMinimum
