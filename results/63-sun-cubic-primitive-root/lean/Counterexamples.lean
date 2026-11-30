import Std

namespace Cubic
def Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Fin n, 2 ≤ d.val → n % d.val ≠ 0

instance (n : Nat) : Decidable (Prime n) := by
  unfold Prime
  infer_instance

def Primitive (p q : Nat) : Prop :=
  ∀ e : Fin (p-1), 0 < e.val → q ^ e.val % p ≠ 1

def cubeForm (x y : Nat) : Nat := x^3+2*y^3

theorem prime71 : Prime 71 := by native_decide
theorem prime5101 : Prime 5101 := by native_decide

set_option maxRecDepth 20000 in
theorem boundedCertificate :
    ∀ p : Fin 2, ∀ x : Fin 18, ∀ y : Fin 14, Prime (y.val+1) →
      Prime (cubeForm x.val y.val) →
      cubeForm x.val y.val < (if p.val=0 then 71 else 5101) →
      ∃ e : Fin ((if p.val=0 then 71 else 5101)-1), 0 < e.val ∧
      cubeForm x.val y.val ^ e.val % (if p.val=0 then 71 else 5101) = 1 := by
  native_decide

theorem noPrimitiveRoot (p x y : Nat) (hp : p=71 ∨ p=5101)
    (hy : Prime (y+1)) (hq : Prime (cubeForm x y)) (h : cubeForm x y < p) :
    ¬ Primitive p (cubeForm x y) := by
  unfold cubeForm at h
  have hx : x < 18 := by
    by_cases hb : x < 18
    · exact hb
    · have h' := Nat.pow_le_pow_left (show 18 ≤ x by omega) 3
      have hc : 5832 ≤ x ^ 3 := h'
      omega
  have hy' : y < 14 := by
    by_cases hb : y < 14
    · exact hb
    · have h' := Nat.pow_le_pow_left (show 14 ≤ y by omega) 3
      have hc : 2744 ≤ y ^ 3 := h'
      omega
  rcases hp with rfl | rfl
  · obtain ⟨e, he, he'⟩ := boundedCertificate ⟨0, by decide⟩ ⟨x,hx⟩ ⟨y,hy'⟩ hy hq h
    intro prim
    exact prim e he he'
  · obtain ⟨e, he, he'⟩ := boundedCertificate ⟨1, by decide⟩ ⟨x,hx⟩ ⟨y,hy'⟩ hy hq h
    intro prim
    exact prim e he he'

#print axioms prime71
#print axioms prime5101
#print axioms noPrimitiveRoot
end Cubic
