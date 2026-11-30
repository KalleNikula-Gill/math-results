import Std

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def freq (xs : List Nat) : List Nat :=
  (List.range ((xs.foldl max 0)+1)).map (fun i => xs.count i)

def cyc : List (List Nat) :=
  [[2,2],[0,0,2],[2,0,1],[1,1,1],[0,3],[1,0,0,1]]

theorem six_cycle : cyc.map freq = cyc.tail ++ [cyc.head!] := by decide

def runHits (x : List Nat) : Nat → Option Nat
  | 0 => if cyc.contains x then some 0 else none
  | k+1 => if cyc.contains x then some 0 else (runHits (freq x) k).map (· + 1)

def bits (n : Nat) : List Nat :=
  if n = 0 then [] else n%2 :: bits (n/2)
termination_by n
decreasing_by omega

def predicted (b : List Nat) : Nat :=
  let z := b.count 0
  let o := b.count 1
  2 * max z o - 3 + if z = o then
    if z = 3 ∨ z = 5 then 4 else if z = 4 then 2 else 0
    else 0

def checkBinary (n : Nat) : Bool :=
  let b := (bits n).reverse
  let p := predicted b
  p % 2 == 1 && runHits b p == some p

theorem finite_binary_inventory : (List.range' 10 9991).all checkBinary = true := by native_decide
