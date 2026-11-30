import Std

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

namespace SomuTran
abbrev Digit := Nat × Nat × Nat × Nat
def ordinary : List Digit := [(1, 4, 3, 4), (4, 6, 3, 4), (2, 7, 4, 3), (1, 6, 5, 2), (5, 8, 4, 3), (3, 8, 2, 5), (2, 6, 2, 5), (4, 5, 2, 5), (3, 4, 3, 4), (1, 5, 4, 3), (1, 3, 2, 5), (7, 8, 5, 2), (2, 5, 5, 2), (2, 3, 3, 4), (4, 7, 5, 2), (6, 8, 3, 4), (1, 7, 3, 4)]
def parity : List Digit := [(1, 4, 4, 7), (4, 6, 6, 4), (2, 7, 4, 6), (2, 4, 6, 6), (5, 8, 4, 6), (1, 2, 6, 6), (5, 7, 6, 6), (3, 7, 6, 6), (3, 4, 6, 4), (1, 5, 4, 6), (5, 6, 6, 6), (3, 6, 6, 6), (4, 8, 6, 6), (2, 3, 6, 4), (1, 8, 6, 6), (6, 8, 6, 4), (1, 7, 6, 4)]
def checkDigit (evenOnly : Bool) (target : Nat) (D : Digit) : Bool :=
  let (a,b,u,v) := D
  let rs := (List.range (u+1)).flatMap fun i =>
    ((List.range (v+1)).filter fun j => !evenOnly || (i+j)%2 == 0).map fun j => (a*i+b*j)%17
  let cap := if evenOnly then 72 else 29
  a>0 && a<17 && b>0 && b<17 && (a^2+b^2)%17==target &&
  u^2+v^2 ≤ cap && (List.range 17).all rs.contains

theorem digit_table :
    ordinary.length = 17 ∧ parity.length = 17 ∧
    ordinary.zipIdx.all (fun (D,t) => checkDigit false t D) = true ∧
    parity.zipIdx.all (fun (D,t) => checkDigit true t D) = true := by native_decide

#print axioms digit_table
end SomuTran
