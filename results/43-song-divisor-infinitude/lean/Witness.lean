import Std

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def divisorTest (bound n : Nat) : Bool :=
  n > 1 && (List.range' 2 (bound-1)).all (fun d => d*d > n || n % d != 0)

def modPow (a n m : Nat) : Nat :=
  if hn : n = 0 then 1 % m
  else
    let t := modPow a (n/2) m
    if n % 2 = 0 then (t*t)%m else (t*t*a)%m
termination_by n
decreasing_by omega

theorem modPow_eq (a n m : Nat) : modPow a n m = a^n % m := by
  rw [modPow]
  split
  · rename_i h
    simp [h]
  · rename_i h
    have eqn := modPow_eq a (n/2) m
    simp only [eqn]
    split
    · rename_i hEven
      have hn : n/2 + n/2 = n := by omega
      calc
        _ = (a^(n/2)%m*a^(n/2))%m := Nat.mul_mod_mod _ _ _
        _ = (a^(n/2)*a^(n/2))%m := Nat.mod_mul_mod _ _ _
        _ = _ := by rw [← Nat.pow_add, hn]
    · rename_i hOdd
      have hn : (n/2 + n/2).succ = n := by omega
      let b := a^(n/2)
      calc
        (b%m*(b%m)*a)%m = ((b%m*(b%m))%m * (a%m))%m := Nat.mul_mod _ _ _
        _ = ((b*b)%m*(a%m))%m := by
          rw [Nat.mul_mod_mod (b%m) b m, Nat.mod_mul_mod b b m]
        _ = ((b*b)%m*a)%m := Nat.mul_mod_mod _ _ _
        _ = (b*b*a)%m := Nat.mod_mul_mod _ _ _
        _ = _ := by dsimp [b]; rw [← Nat.pow_add, ← Nat.pow_succ, hn]
termination_by n
decreasing_by omega

def exponents (f : Nat) : List (Nat × Nat × Nat × Nat × Nat × Nat) :=
  [(448,448,f,67,33,2),(448,f,448,17,8,2),(f,448,448,17,16,1)]

def residueRow (row : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (a,b,c,ell,t,mul) := row
  (528 % (ell-1) = 0) && (c % (ell-1) = 0) &&
  ((modPow 2 (a-2) ell * modPow 3 b ell)%ell = t) &&
  ((mul*t+1)%ell = 0)

theorem residue_obstructions : (exponents 198).all residueRow = true := by native_decide

theorem compact_count :
    2 * 449^2 * 199 = 80237198 ∧ 199 % 528 = 199 ∧ 199 % 4 = 3 ∧
    divisorTest 22 449 = true ∧ divisorTest 15 199 = true := by native_decide
