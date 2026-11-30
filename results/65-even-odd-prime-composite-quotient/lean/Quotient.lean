import Std

namespace CompositeQuotient

def HasProperDivisor (v : Nat) : Prop :=
  ∃ r : Nat, 1 < r ∧ r < v ∧ r ∣ v

/-- The product gap in the paper is sufficient to turn the witness
prime into a proper divisor. -/
theorem productGap (p q U L r : Nat)
    (Lq : L ≤ q) (pq : p*q ≤ U) (gap : U < L*(L-1))
    (rpos : 1 < r) (rsmall : r < p) (rdvd : r ∣ q-1) :
    HasProperDivisor (q-1) := by
  have hp : p < L-1 := by
    by_cases hh : p < L-1
    · exact hh
    · have hm := Nat.mul_le_mul (show L-1 ≤ p by omega) Lq
      rw [Nat.mul_comm (L-1) L] at hm
      omega
  exact ⟨r, rpos, by omega, rdvd⟩

theorem smallestComputedQuotients :
    HasProperDivisor (110/5-1) ∧ HasProperDivisor (110/11-1) := by
  exact ⟨⟨3, by decide, by decide, by decide⟩, ⟨3, by decide, by decide, by decide⟩⟩

#print axioms productGap
#print axioms smallestComputedQuotients
end CompositeQuotient
