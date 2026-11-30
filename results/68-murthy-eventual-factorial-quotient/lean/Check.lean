import Std

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000


def bigN : Nat := 2^3321927 - 2
def bigT : Nat := 2^3321926 - 1

theorem millionDigitArgument :
    10^999999 ≤ bigN ∧ bigN < 10^1000000 ∧ bigN = 2*bigT := by native_decide

def factorialVal2 (n : Nat) : Nat :=
  ((List.range' 1 n.log2).map fun j => n / 2^j).foldl (· + ·) 0

theorem firstCandidateDeficit :
    ((List.range' 2 149).map (· * 2)).all (fun h =>
      2 * factorialVal2 (2^h) == factorialVal2 (2^(h+1)-2) + h) := by native_decide

theorem mersenneCompositeFactorization (k : Nat) :
    2^(k+k)-1 = (2^k-1)*(2^k+1) := by
  rw [Nat.pow_add]
  have h : 0 < (2:Nat)^k := Nat.pow_pos (by decide)
  rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
  omega

#print axioms millionDigitArgument
#print axioms firstCandidateDeficit
#print axioms mersenneCompositeFactorization
