import Std

namespace QuarticQuadratic

/-- Trial-division definition of prime. -/
def Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Fin n, 2 ≤ d.val → n % d.val ≠ 0

instance (n : Nat) : Decidable (Prime n) := by
  unfold Prime
  infer_instance

/-- No positive smaller exponent gives 1; equivalent to order p-1 for
a nonzero residue modulo the prime p. -/
def Primitive (p q : Nat) : Prop :=
  ∀ e : Fin (p-1), 0 < e.val → q ^ e.val % p ≠ 1

theorem prime71 : Prime 71 := by native_decide

set_option maxRecDepth 20000 in
theorem boundedCertificate :
    ∀ x : Fin 3, ∀ y : Fin 9, Prime (y.val+1) →
      Prime (x.val^4+y.val^2) → x.val^4+y.val^2 < 71 →
      ∃ e : Fin 70, 0 < e.val ∧ (x.val^4+y.val^2)^e.val % 71 = 1 := by
  native_decide

theorem noPrimitiveRootAt71 (x y : Nat) (hy : Prime (y+1))
    (hq : Prime (x^4+y^2)) (h : x^4+y^2 < 71) :
    ¬ Primitive 71 (x^4+y^2) := by
  have hx : x < 3 := by
    by_cases hb : x < 3
    · exact hb
    · have h' := Nat.pow_le_pow_left (show 3 ≤ x by omega) 4
      have hc : 81 ≤ x ^ 4 := h'
      omega
  have hy' : y < 9 := by
    by_cases hb : y < 9
    · exact hb
    · have h' := Nat.pow_le_pow_left (show 9 ≤ y by omega) 2
      have hc : 81 ≤ y ^ 2 := h'
      omega
  obtain ⟨e, he, he'⟩ := boundedCertificate ⟨x,hx⟩ ⟨y,hy'⟩ hy hq h
  intro prim
  exact prim e he he'

#print axioms prime71
#print axioms noPrimitiveRootAt71
end QuarticQuadratic
