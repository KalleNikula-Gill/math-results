import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

namespace SunPrimeSquare

/-- An inert prime cannot divide a quadratic norm exactly once. -/
theorem norm_dvd_square {q : Nat} [Fact q.Prime] (t x y : Nat)
    (hns : ¬IsSquare (-(t : ZMod q))) (hd : q ∣ x^2+t*y^2) :
    q^2 ∣ x^2+t*y^2 := by
  have hz := (ZMod.natCast_eq_zero_iff (x^2+t*y^2) q).2 hd
  push_cast at hz
  have hy : (y : ZMod q)=0 := by
    by_contra hny
    apply hns
    refine ⟨(x : ZMod q) / (y : ZMod q), ?_⟩
    field_simp
    linear_combination -hz
  have hx : (x : ZMod q)=0 := by
    rw [hy] at hz
    simp at hz
    exact hz
  obtain ⟨a,ha⟩ := (ZMod.natCast_eq_zero_iff x q).1 hx
  obtain ⟨b,hb⟩ := (ZMod.natCast_eq_zero_iff y q).1 hy
  exact ⟨a^2+t*b^2, by rw [ha,hb]; ring⟩

/-- A residue condition on an arbitrary shifted square excludes either norm
when the negative coefficient is not a square at the chosen prime. -/
theorem obstruction {q : Nat} [Fact q.Prime] (P c j t x y : Nat)
    (hns : ¬IsSquare (-(t : ZMod q))) (hb : q ∣ P^2 - c*4^j)
    (h1 : ¬q^2 ∣ P^2 - c*4^j) : P^2 ≠ x^2+t*y^2+c*4^j := by
  intro h
  have e : P^2 - c*4^j = x^2+t*y^2 := by omega
  rw [e] at hb h1
  exact h1 (norm_dvd_square t x y hns hb)

#print axioms norm_dvd_square
#print axioms obstruction
end SunPrimeSquare
