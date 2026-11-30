import Std

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def powModGo (m : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel+1, x, n, acc =>
    if n = 0 then acc else
    powModGo m fuel (x*x % m) (n/2) (if n % 2 = 1 then acc*x % m else acc)

def powMod (x n m : Nat) : Nat := powModGo m (n.log2+1) (x%m) n (1%m)

def noDiv (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel+1, d => if n < d*d then true else n%d != 0 && noDiv n fuel (d+1)

def primeCheck (n : Nat) : Bool :=
  decide (2 ≤ n) &&
  noDiv n n 2

def q : Nat := 5444724865071564684659
def u : Nat := 406297463655737
def cover := [3,5,17,257,65537,641,6700417]
def factorsU := [2,2,2,43,269,271,16201831]
def factorsQ := [2,6700417,u]

def orderChecks (n a : Nat) (fs : List Nat) : Bool :=
  fs.foldl (· * ·) 1 == n-1 && powMod a (n-1) n == 1 &&
  fs.all (fun f => Nat.gcd ((powMod a ((n-1)/f) n + n -1) % n) n == 1)

theorem exactOrderChecks :
    (cover ++ factorsU).all primeCheck && orderChecks u 3 factorsU &&
      orderChecks q 2 factorsQ := by native_decide

theorem sixtyFourCoverChecks :
    cover.all (fun p => powMod 2 64 p == 1 && powMod q 2 p == 1) &&
      (List.range 64).all (fun v => cover.any (fun p => (powMod 2 v p * (q % p))%p == 1)) :=
  by native_decide

theorem elementaryCongruences :
    q%8 = 3 ∧ q%3 = 2 ∧ u%4 = 1 ∧ 6700417%4 = 1 ∧ 2*q = 10889449730143129369318 :=
  by native_decide

theorem giantExampleLength :
    10^1000017 ≤ (2*q)^45379 ∧ (2*q)^45379 < 10^1000018 ∧ 45379%2 = 1 := by
  native_decide

#print axioms exactOrderChecks
#print axioms sixtyFourCoverChecks
#print axioms elementaryCongruences
#print axioms giantExampleLength
