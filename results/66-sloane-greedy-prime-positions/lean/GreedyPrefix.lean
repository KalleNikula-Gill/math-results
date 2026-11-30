import Std

namespace SloaneSequence

def prime (n : Nat) : Bool :=
  2 ≤ n && (List.range' 2 (n-2)).all (fun d => n % d ≠ 0)

def eligible (seen : List Nat) (previous x : Nat) : Bool :=
  !(seen.contains x) && previous.gcd x = 1 && x ≠ previous+1

def check (seen : List Nat) (previous : Nat) : List Nat → Bool
  | [] => true
  | x::xs =>
    eligible seen previous x &&
    (List.range' 1 (x-1)).all (fun y => !(eligible seen previous y)) &&
    check (x::seen) x xs

def first18 : List Nat := [1,3,2,5,4,7,6,11,8,13,9,14,17,10,19,12,23,15]

theorem exactGreedyPrefix : check [1] 1 (first18.drop 1) = true := by native_decide
theorem oddEdges :
    (List.zip first18 (first18.drop 1)).filter (fun (a,b) => a%2=1 && b%2=1)
      = [(1,3),(13,9),(23,15)] := by native_decide
theorem earlyPrimePositions :
    ((List.range' 1 first18.length).zip first18).filter (fun (_,p) => p≥5 && prime p)
      = [(4,5),(6,7),(8,11),(10,13),(13,17),(15,19),(17,23)] := by native_decide

/-- Eliminates the missing-even count from the two first18-count identities. -/
theorem parityCount (n p eps j he ho : Int)
    (heq1 : j = eps+he-ho) (heq2 : n = p+eps-he-ho) :
    n = p+2*eps-j-2*ho := by omega

#print axioms exactGreedyPrefix
#print axioms oddEdges
#print axioms earlyPrimePositions
#print axioms parityCount
end SloaneSequence
