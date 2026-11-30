import Std

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000


def f (x : Nat) : Nat := x^3-x+8

def cubeGo (n : Nat) : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel+1, a, b =>
    if b ≤ a+1 then a else
    let m := (a+b)/2
    if m^3 ≤ n then cubeGo n fuel m b else cubeGo n fuel a m

def cubeCandidate (n : Nat) : Nat := cubeGo n (n.log2+2) 0 (n+1) + 1

def check (e : Nat) : Bool :=
  let v := 2^e
  let x := cubeCandidate v
  decide ((x-1)^3 ≤ v ∧ v < x^3 ∧ (x < 9 ∨ f x ≠ v))

theorem allOddExponentsBelow219Check :
    (List.range' 1 109 2).all check := by native_decide

theorem smallTetrahedralSolutionsCheck :
    ((List.range' 2 7).filter (fun x => f x == 2^(f x).log2)) = [3,5,8] := by
  native_decide

#print axioms allOddExponentsBelow219Check
#print axioms smallTetrahedralSolutionsCheck
