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

theorem newSum (q k : Nat) : q*k+q = q*(k+1) := by
  rw [Nat.mul_add, Nat.mul_one]

theorem residueMonotone (l l' r q' : Nat) (hr : 0 < r)
    (hq : r ≤ q') (hb : q'*l' ≤ r*l) : l' ≤ l := by
  have h : r*l' ≤ r*l := Nat.le_trans (Nat.mul_le_mul_right l' hq) hb
  exact Nat.le_of_mul_le_mul_left h hr

theorem equalityForcesNext (l r q' : Nat) (hl : 0 < l)
    (hq : r ≤ q') (hb : q'*l ≤ r*l) : q' = r := by
  exact Nat.le_antisymm (Nat.le_of_mul_le_mul_right hb hl) hq

theorem exactHitConditions (prev cur next shift : Int) :
    (prev+cur+shift < 2*cur ∧ 2*cur ≤ cur+next+shift) ↔
      (cur-prev>shift ∧ next-cur≥ -shift) := by omega

def lpf (n : Nat) : Nat :=
  ((List.range' 2 (n-1)).filter (fun d => n % d == 0 && primeCheck d)).getLastD 1

def switches (fuel sum : Nat) : List (Nat × Nat × Nat × Nat) :=
  let go := fun (s, events) t =>
    let q := lpf s
    let u := s+q
    let r := lpf u
    (u, if r>q then (t,q,r,u/(q*r))::events else events)
  ((List.range' 2 fuel).foldl go (sum,[])).2.reverse

theorem firstSeedTwoSwitch : switches 3 2 = [(3,2,3,1)] := by native_decide

#print axioms newSum
#print axioms residueMonotone
#print axioms equalityForcesNext
#print axioms exactHitConditions
#print axioms firstSeedTwoSwitch
