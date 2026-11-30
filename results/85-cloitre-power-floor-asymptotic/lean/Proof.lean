import Std
set_option maxRecDepth 2048
set_option maxHeartbeats 0
namespace FloorRatio
def floorpow (n k : Nat) : Nat := (n+1)^k / n^k
def hits (n k : Nat) : Bool := n*floorpow n (k+1) == (n+1)*floorpow n k
theorem first_crossing_709 :
    hits 709 4658 = true ∧
    (Array.range 4658).all (fun k => !(hits 709 k)) = true ∧
    floorpow 709 4658 = 709 ∧ floorpow 709 4659 = 710 := by native_decide

theorem floor_divisibility (n a b : Nat) (h : n*b=(n+1)*a) : n ∣ a := by
  apply Nat.dvd_of_mod_eq_zero
  have hh := congrArg (fun x => x%n) h
  change (n*b)%n = ((n+1)*a)%n at hh
  rw [Nat.mul_mod_right, Nat.add_mul, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.one_mul] at hh
  exact hh.symm

#print axioms first_crossing_709
#print axioms floor_divisibility
end FloorRatio
