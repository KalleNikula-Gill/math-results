import Std
set_option maxRecDepth 2048
set_option maxHeartbeats 0
namespace NinesComplement
theorem square_sum_mod4 (a b : Nat) : (a*a+b*b)%4 ≠ 3 := by
  have h : ∀ i j : Fin 4, (i.val*i.val+j.val*j.val)%4 ≠ 3 := by decide
  have mm : ∀ n : Nat, n*n%4 = (n%4)*(n%4)%4 := by intro n; exact Nat.mul_mod _ _ _
  rw [Nat.add_mod, mm a, mm b, ←Nat.add_mod]
  exact h ⟨a%4,Nat.mod_lt _ (by decide)⟩ ⟨b%4,Nat.mod_lt _ (by decide)⟩

theorem no_positive_square_complements (d a b : Nat)
    (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) : a*a+b*b ≠ 10^d-1 := by
  intro h
  by_cases h1 : d = 1
  · subst d
    have hab : a*a+b*b = 9 := h
    have ha3 : a ≤ 3 := by
      apply Classical.byContradiction
      intro ht
      have hlt : 9 < a*a := by
        have hh : 4*4 ≤ a*a := Nat.mul_le_mul (by omega) (by omega)
        omega
      omega
    have hb3 : b ≤ 3 := by
      apply Classical.byContradiction
      intro ht
      have hlt : 9 < b*b := by
        have hh : 4*4 ≤ b*b := Nat.mul_le_mul (by omega) (by omega)
        omega
      omega
    have small : ∀ i j : Fin 4, 0 < i.val → 0 < j.val → i.val*i.val+j.val*j.val ≠ 9 := by decide
    exact small ⟨a, by omega⟩ ⟨b, by omega⟩ ha hb hab
  · have hd' : d = (d-2)+2 := by omega
    have hd2 : 10^d=10^(d-2)*100 := by
      calc
        10^d = 10^(d-2+2) := congrArg (fun e : Nat => 10^e) hd'
        _ = 10^(d-2)*100 := Nat.pow_add 10 (d-2) 2
    have hq : 1 ≤ 10^(d-2) := Nat.one_le_pow _ _ (by decide)
    have hm : (10^d-1)%4=3 := by
      rw [hd2]
      omega
    exact square_sum_mod4 a b ((congrArg (fun z => z%4) h).trans hm)

theorem repunit (r q : Nat) (h : 9*r + 1 = q) : 2*r + 7*r = q-1 := by omega

#print axioms no_positive_square_complements
#print axioms repunit
end NinesComplement
