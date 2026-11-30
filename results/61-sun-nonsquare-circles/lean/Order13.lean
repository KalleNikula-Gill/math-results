import Std

namespace NonsquareCircles

def square13 : Fin 6 → Nat :=
  fun i => #[1,3,4,9,10,12][i.val]!

def nonsquare13 (x : Nat) : Bool :=
  x ≠ 0 && ([1,3,4,9,10,12] : List Nat).all (· != x)

def differences13 (l : List Nat) : List Nat :=
  List.zipWith (fun a b => (a+13-b)%13) l (l.drop 1 ++ l.take 1)

/-- Explicit witness for the weaker, original difference requirement. -/
theorem witness13 :
    ((differences13 [1,9,4,12,10,3]).all nonsquare13) = true ∧
    (differences13 [1,9,4,12,10,3]) = [5,5,5,2,7,2] := by decide

/-- Under the explicit six-square roster, no ordering has six distinct
directed nonsquare differences. This covers all starting vertices. -/

theorem noDistinctDifferences13 :
    ∀ a b c d e f : Fin 6,
    let v := [a,b,c,d,e,f].map square13
    v.Nodup → (differences13 v).all nonsquare13 = true →
      ¬ (differences13 v).Nodup := by native_decide

#print axioms witness13
#print axioms noDistinctDifferences13
end NonsquareCircles
