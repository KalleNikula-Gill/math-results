import Std
set_option maxRecDepth 2048
set_option maxHeartbeats 0
namespace PrimitiveCircles

def signValue (plus : Bool) (p x y : Nat) : Nat :=
  (if plus then x*x+y else p+x*x-y)%p
def interval (p : Nat) : List Nat := (List.range (p/2)).map (·+1)

def hasCycleAux (allow : Nat → Nat → Bool) (first : Nat) :
    Nat → Nat → List Nat → Bool
  | 0, last, _ => allow last first
  | fuel+1, last, rest =>
    rest.any (fun y => allow last y && hasCycleAux allow first fuel y (rest.filter (· != y)))
def hasCycle (p : Nat) (allow : Nat → Nat → Bool) : Bool :=
  let rest := (interval p).drop 1
  hasCycleAux allow 1 rest.length 1 rest

def primitive (p g : Nat) : Bool :=
  g%p != 0 && ((List.range (p-1)).drop 1).all (fun e => g^e%p != 1)

def primes : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
def cutoff (r j v : Nat) : Bool :=
  let p := max (2^25) (((primes.take r).foldl (·*·) 1)+1)
  let a : Rat := ((primes.take j).map (fun (q : Nat) => 1-(1/(q : Rat)))).foldl (·*·) 1
  let h : Rat := (((primes.take r).drop j).map (fun (q : Nat) => 1/(q : Rat))).sum
  let beta := a*(1-h)
  let z : Rat := ((2^j : Nat) : Rat)*(1+((r-j : Nat) : Rat)-2*h)/(1-h)-1
  let deg : Rat := 15/14+((p.log2+1 : Nat) : Rat)/4
  h<1 && p≤v*v && beta*((((p-3 : Nat) : Rat)/2)-z*deg*(v : Rat)) ≥
    4*(z*((v+2 : Nat) : Rat)+3)

theorem all_ten_cutoff_inequalities :
    ([(1, 5793), (1, 5793), (1, 5793), (1, 5793), (1, 5793), (2, 5793), (2, 5793), (2, 5793), (2, 14937), (2, 80435)] : List (Nat × Nat)).zipIdx.all
      (fun ((j,v),i) => cutoff (i+1) j v) = true := by native_decide

theorem sharpness :
    hasCycle 13 (fun x y => primitive 13 (signValue true 13 x y)) = false ∧
    hasCycle 11 (fun x y => primitive 11 (signValue false 11 x y)) = false := by native_decide

#print axioms all_ten_cutoff_inequalities
#print axioms sharpness
end PrimitiveCircles
