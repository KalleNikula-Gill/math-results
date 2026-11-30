import Std

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def squareTest (n bound : Nat) : Bool :=
  (List.range (bound+1)).any (fun x => x*x == n)

def unordered (K bnd : Nat) : List (Nat × Nat) :=
  ((List.range' 1 bnd).filter (fun a =>
    K%a == 0 && a ≤ K/a && squareTest (K/a-a) bnd)).map (fun a => (a,K/a))

def finiteCurveCount (b p : Nat) : Nat :=
  1 + (List.range p).foldl (fun s x => s +
    ((List.range p).filter (fun y => y*y%p == (x*x*x+b*x)%p)).length) 0

theorem baseline_counts :
    unordered 1 1 = [(1,1)] ∧ unordered 2 2 = [(1,2)] ∧
    unordered 3 3 = [] ∧ unordered 225 15 = [(9,25),(15,15)] ∧
    unordered 36 6 = [(2,18),(3,12),(6,6)] ∧
    unordered 360000 600 = [(200,1800),(300,1200),(576,625),(600,600)] := by
  native_decide

theorem point_counts :
    finiteCurveCount 8 3 = 4 ∧ finiteCurveCount 8 5 = 10 ∧
    finiteCurveCount 144 5 = 8 ∧ finiteCurveCount 144 11 = 12 ∧
    100 * (9^2-144 : Int)^2 = 49 * (4*9*(9^2+144)) := by decide
