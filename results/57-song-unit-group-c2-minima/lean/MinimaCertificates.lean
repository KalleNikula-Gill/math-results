import Std

namespace UnitGroupMinima

def primesUpTo (n : Nat) : List Nat :=
  (List.range' 2 (n-1)).filter fun p =>
    (List.range' 2 (p-2)).all fun q => p%q != 0

def prefixChoices := (primesUpTo 179).drop 1
def features (P : List Nat) : List Nat :=
  (2 :: (primesUpTo 179).drop 1).map fun q =>
    (P.filter fun p => (p-1) % (if q=2 then 4 else q) = 0).length

def peak (P : List Nat) : Nat := (features P).foldl max 0

def tally (l : List Nat) : Nat := l.foldl (·*·) 1

def m11 : List Nat := [3,5,7,11,23,47,59,83,107,167]
def m12 : List Nat := [3,5,7,11,17,19,23,47,59,71,83,107]

theorem candidates :
    8*(tally m11)=874033378060920 ∧ 8*(tally m12)=120025194365695080 ∧
    peak m11=1 ∧ peak m12=2 := by native_decide

theorem failureOfDivisibility :
    874033378060920 % 167 = 0 ∧ 120025194365695080 % 167 = 1 := by decide

def bucket (u v : Bool) : List Nat :=
  prefixChoices.filter (fun p => ((p-1)%4=0)==u && ((p-1)%3=0)==v)

def lower (k t : Nat) : Nat :=
  let vals := (List.range (t+1)).flatMap fun w =>
    (List.range (t-w+1)).flatMap fun u =>
      (List.range (t-w+1)).filterMap fun v =>
        if k<w+u+v then none else
        some (8 * (tally ((bucket false false).take (k-w-u-v))) *
          (tally ((bucket true false).take u)) * (tally ((bucket false true).take v)) *
          (tally ((bucket true true).take w)))
  vals.foldl min (2^128)

theorem lowerBoundProducts :
    lower 11 2 = 1121730788464440 ∧ lower 12 2 = 120025194365695080 ∧
    lower 13 3 = 1008435978829531560 := by native_decide

theorem highCaps :
    874033378060920 < 8*(tally (prefixChoices.take 12)) ∧
    120025194365695080 < 8*(tally (prefixChoices.take 14)) := by native_decide

#print axioms candidates
#print axioms failureOfDivisibility
#print axioms lowerBoundProducts
#print axioms highCaps
end UnitGroupMinima
