import Std

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def divisorTest (bound n : Nat) : Bool :=
  n > 1 && (List.range' 2 (bound-1)).all (fun d => d*d > n || n % d != 0)

def factorSignature (n : Nat) : List Nat := Id.run do
  let mut r := n
  let mut exps := []
  for p in List.range' 2 3999 do
    if p*p > r then break
    let mut e := 0
    for _ in List.range 24 do
      if r%p != 0 then break
      r := r / p
      e := e + 1
    if e > 0 then exps := e :: exps
  if r > 1 then exps := 1 :: exps
  return exps.mergeSort

def eligible (x y : Nat) : Bool :=
  x < y && Nat.gcd x y == 1 && factorSignature x != factorSignature y

theorem compact_gap :
    factorSignature 14986230 = [1,1,1,1,1] ∧
    factorSignature 14986231 = [1,1,1,1,1] ∧
    factorSignature 14986241 = [1,1] ∧
    divisorTest 4000 14986229 = true ∧
    eligible 14986229 14986230 = true ∧
    eligible 14986230 14986241 = true ∧
    (List.range' 14986231 10).all (fun y => !eligible 14986230 y) = true := by
  native_decide
