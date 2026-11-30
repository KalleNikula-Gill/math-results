import Std

set_option maxHeartbeats 2500000

namespace SunCube

private theorem fin16 : ∀ a b : Fin 16,
    let z := (a.val^2 + 2*b.val^2) % 16
    z ≠ 10 ∧ z ≠ 7 ∧ z ≠ 5 ∧ z ≠ 13 := by native_decide

private theorem fin25 : ∀ a b : Fin 25,
    let z := (a.val^2 + 2*b.val^2) % 25
    z ≠ 15 ∧ z ≠ 10 ∧ z ≠ 20 ∧ z ≠ 5 := by native_decide

private theorem norm_mod (x y n : Nat) :
    (x^2 + 2*y^2) % n = ((x % n)^2 + 2*(y % n)^2) % n := by
  calc
    _ = (x^2 % n + ((2 % n) * (y^2 % n)) % n) % n := by
      rw [Nat.add_mod, Nat.mul_mod 2]
    _ = _ := by
      rw [Nat.pow_mod x, Nat.pow_mod y]
      rw [Nat.add_mod ((x % n)^2) (2*(y % n)^2), Nat.mul_mod 2]

theorem four_progressions (m : Nat)
    (hm : m % 400 = 53 ∨ m % 400 = 213 ∨ m % 400 = 293 ∨ m % 400 = 373)
    (x y e : Nat) : m^3 ≠ x^2 + 2*y^2 + 3*2^e := by
  intro h
  have hm16 : m % 16 = 5 := by omega
  have hc16 : m^3 % 16 = 13 := by rw [Nat.pow_mod, hm16]
  have hf16 := fin16 ⟨x % 16, Nat.mod_lt _ (by decide)⟩ ⟨y % 16, Nat.mod_lt _ (by decide)⟩
  dsimp only at hf16
  rw [← norm_mod] at hf16
  have g16 := congrArg (fun t : Nat => t % 16) h
  change m^3 % 16 = (x^2 + 2*y^2 + 3*2^e) % 16 at g16
  rw [hc16,Nat.add_mod] at g16
  rcases (show e=0 ∨ e=1 ∨ e=2 ∨ e=3 ∨ e ≥ 4 from by omega) with rfl|rfl|rfl|rfl|he
  · have hr : 3 * 2^0 % 16 = 3 := by decide
    rw [hr] at g16
    exact hf16.1 (by omega)
  · have hr : 3 * 2^1 % 16 = 6 := by decide
    rw [hr] at g16
    exact hf16.2.1 (by omega)
  · have hf25 := fin25 ⟨x % 25, Nat.mod_lt _ (by decide)⟩ ⟨y % 25, Nat.mod_lt _ (by decide)⟩
    dsimp only at hf25
    rw [← norm_mod] at hf25
    have g25 := congrArg (fun t : Nat => t % 25) h
    change m^3 % 25 = (x^2 + 2*y^2 + 3*2^2) % 25 at g25
    have hr : 3 * 2^2 % 25 = 12 := by decide
    rw [Nat.pow_mod m, Nat.add_mod, hr] at g25
    rcases (show m%25 = 3 ∨ m%25 = 13 ∨ m%25 = 18 ∨ m%25 = 23 from by omega) with h3|h13|h18|h23
    · rw [h3] at g25
      have hc : 3^3 % 25 = 2 := by decide
      rw [hc] at g25
      exact hf25.1 (by omega)
    · rw [h13] at g25
      have hc : 13^3 % 25 = 22 := by decide
      rw [hc] at g25
      exact hf25.2.1 (by omega)
    · rw [h18] at g25
      have hc : 18^3 % 25 = 7 := by decide
      rw [hc] at g25
      exact hf25.2.2.1 (by omega)
    · rw [h23] at g25
      have hc : 23^3 % 25 = 17 := by decide
      rw [hc] at g25
      exact hf25.2.2.2 (by omega)
  · have hr : 3 * 2^3 % 16 = 8 := by decide
    rw [hr] at g16
    exact hf16.2.2.1 (by omega)
  · have hr : 3*2^e % 16 = 0 := by
      obtain ⟨k,hk⟩ : ∃ k, e=4+k := ⟨e-4,by omega⟩
      rw [hk, Nat.pow_add, Nat.mul_mod 3, Nat.mul_mod (2^4)]
      simp
    rw [hr] at g16
    exact hf16.2.2.2 (by omega)

theorem arbitrarily_large_exceptions (B : Nat) :
    ∃ m : Nat, B < m ∧ ∀ x y e, m^3 ≠ x^2 + 2*y^2 + 3*2^e := by
  refine ⟨400*(B+1)+53, by omega, ?_⟩
  exact four_progressions _ (Or.inl (by omega))

#print axioms four_progressions
#print axioms arbitrarily_large_exceptions
end SunCube
