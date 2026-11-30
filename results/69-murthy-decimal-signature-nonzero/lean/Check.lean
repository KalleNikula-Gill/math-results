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

def digitLen (n : Nat) : Nat := (toString n).length

def vFactor (n p : Nat) : Nat :=
  ((List.range' 1 n.log2).takeWhile (fun e => n % p^e == 0)).length

def signature (n : Nat) : List Nat :=
  (((List.range' 2 (n-1)).filter (fun p => n%p == 0 && primeCheck p)).map (vFactor n)).mergeSort

def rows : List (Nat × Nat × Nat × Nat) :=
  [(2,1,23,1),(3,1,307,1),(4,1,67,2),(5,1,50021,1),(6,2,300007,1),
   (8,1,431,3),(9,1,30011,2),(16,1,6329,4)]

def validSmall (n k q e : Nat) : Bool :=
  let m := k*q^e
  let place := 10^(n-digitLen n)
  primeCheck q && k%q != 0 && digitLen m == n && m/place == n &&
    ((e :: signature k).mergeSort == signature n)

theorem finiteWitnesses : rows.all (fun (n,k,q,e) => validSmall n k q e) := by
  native_decide

theorem boundOverSmallCutoff :
    ([7] ++ (List.range' 10 14).erase 16).all
       (fun n => (List.range' 2 (n-1)).any (fun p =>
           primeCheck p && n%p == 0 && n%(p*p) != 0 && p*10^(n-digitLen n) > 396738)) := by
  native_decide

#print axioms finiteWitnesses
#print axioms boundOverSmallCutoff
