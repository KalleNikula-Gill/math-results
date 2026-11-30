import Std
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace SunBinaryForms

private theorem finite_gap : ∀ a b : Fin 8,
    (a.val^2 + 2*b.val^2)%8 ≠ 7 ∧
    (a.val^2 + 5*b.val^2)%8 ≠ 7 := by native_decide

private theorem norm_mod (t x y : Nat) :
    (x^2 + t*y^2)%8 = ((x%8)^2 + t*(y%8)^2)%8 := by
  calc
    _ = (x^2 % 8 + ((t % 8) * (y^2 % 8)) % 8) % 8 := by
      rw [Nat.add_mod, Nat.mul_mod t]
    _ = _ := by
      rw [Nat.pow_mod x, Nat.pow_mod y]
      rw [Nat.add_mod ((x % 8)^2) (t*(y % 8)^2), Nat.mul_mod t]

private theorem shift_multiple (c e : Nat) (he : 3 ≤ e) : 8 ∣ c*2^e := by
  obtain ⟨k,hk⟩ : ∃ k, e=3+k := ⟨e-3,by omega⟩
  rw [hk,Nat.pow_add,Nat.mul_left_comm]
  exact Nat.dvd_mul_right 8 _

theorem one_exponent_small (N x y a b t c : Nat)
    (hN : N%8 = 7) (ht : t=2 ∨ t=5)
    (h : N=x^2+t*y^2+2^a+c*2^b) : a ≤ 2 ∨ b ≤ 2 := by
  by_cases ha0 : a ≤ 2
  · exact Or.inl ha0
  by_cases hb0 : b ≤ 2
  · exact Or.inr hb0
  exfalso
  have ha := Nat.dvd_iff_mod_eq_zero.mp (shift_multiple 1 a (by omega))
  rw [Nat.one_mul] at ha
  have hb := Nat.dvd_iff_mod_eq_zero.mp (shift_multiple c b (by omega))
  have hmod := congrArg (· % 8) h
  change N%8=(x^2+t*y^2+2^a+c*2^b)%8 at hmod
  rw [hN, Nat.add_mod (x^2+t*y^2+2^a), hb, Nat.add_zero, Nat.mod_mod,
    Nat.add_mod (x^2+t*y^2), ha, Nat.add_zero, Nat.mod_mod] at hmod
  rw [norm_mod] at hmod
  have f := finite_gap ⟨x%8,Nat.mod_lt _ (by decide)⟩ ⟨y%8,Nat.mod_lt _ (by decide)⟩
  rcases ht with rfl|rfl
  · exact f.1 hmod.symm
  · exact f.2 hmod.symm

#print axioms one_exponent_small
end SunBinaryForms
