import Std
set_option maxHeartbeats 0
namespace RepeatAppend
/-- Integer formed by writing the exact decimal block 109890 successively r times. -/
def repeats : Nat → Nat
  | 0 => 0
  | r+1 => 1000000*repeats r + 109890
def appendOne (r : Nat) : Nat := 10*repeats r+1

theorem algebra (r : Nat) : 91*appendOne r+9 = (10*1000^r)^2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have hpow : (10*1000^(r+1))^2 = 1000000*(10*1000^r)^2 := by
      rw [Nat.pow_succ]
      grind
    rw [hpow, ←ih]
    simp [appendOne,repeats]
    omega

private theorem orderTwo (r : Nat) :
    (10*1000^r)%91=10 ∨ (10*1000^r)%91=81 := by
  induction r with
  | zero => decide
  | succ r ih =>
    have h : 10*1000^(r+1) = (10*1000^r)*1000 := by rw [Nat.pow_succ, Nat.mul_assoc]
    rw [h,Nat.mul_mod]
    rcases ih with h | h
    · rw [h]; decide
    · rw [h]; decide

private theorem factors (r : Nat) (hr : 0 < r) :
    ∃ a b : Nat, 1<a ∧ 1<b ∧ appendOne r=a*b := by
  let x := 10*1000^r
  have h10k : 1000 ≤ 1000^r := Nat.le_pow hr
  have hx : 10000 ≤ x := Nat.mul_le_mul_left 10 h10k
  have hmod : x%91=10 ∨ x%91=81 := orderTwo r
  have hm7 : x%91%7 = x%7 := Nat.mod_mod_of_dvd x (by decide)
  have hm13 : x%91%13 = x%13 := Nat.mod_mod_of_dvd x (by decide)
  have hh : 91*appendOne r = (x-3)*(x+3) := by
    have he := algebra r
    change 91*appendOne r+9=x^2 at he
    have hx' := Nat.sub_add_cancel (show 3≤x by omega)
    grind
  rcases hmod with h | h
  · have hx7 : x%7=3 := by rw [←hm7,h]
    have hx13 : x%13=10 := by rw [←hm13,h]
    let a := (x-3)/7
    let b := (x+3)/13
    have ha : 7*a = x-3 := by dsimp only [a]; omega
    have hb : 13*b = x+3 := by dsimp only [b]; omega
    refine ⟨a,b,by omega, by omega, Nat.eq_of_mul_eq_mul_left (n := 91) (by decide) ?_⟩
    rw [hh,←ha,←hb]
    grind
  · have hx7 : x%7=4 := by rw [←hm7,h]
    have hx13 : x%13=3 := by rw [←hm13,h]
    let a := (x-3)/13
    let b := (x+3)/7
    have ha : 13*a = x-3 := by dsimp only [a]; omega
    have hb : 7*b = x+3 := by dsimp only [b]; omega
    refine ⟨a,b,by omega, by omega, Nat.eq_of_mul_eq_mul_left (n := 91) (by decide) ?_⟩
    rw [hh,←ha,←hb]
    grind

theorem counterexample :
    10^5 < 109890 ∧ 109890 < 10^6 ∧
    ∀ r : Nat, 0<r → ∃ a b : Nat, 1<a ∧ 1<b ∧ appendOne r=a*b := by
  exact ⟨by decide,by decide,factors⟩

#print axioms counterexample
end RepeatAppend
