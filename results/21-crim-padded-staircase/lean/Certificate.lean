import Std
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CRIM
abbrev Partition := List Nat

def transpose (p : Partition) : Partition :=
  (List.range (p.head?.getD 0)).map fun j => (p.filter (fun part => j < part)).length

def del (p : Partition) (i : Nat) : Partition := p.take i ++ p.drop (i+1)

def rowOptions (p : Partition) : List Partition :=
  (List.range p.length).map (del p)

def options (p : Partition) : List Partition :=
  (rowOptions p ++ ((rowOptions (transpose p)).map transpose)).eraseDups

def mex (values : List Nat) : Nat :=
  ((List.range (values.length+1)).find? (fun x => !values.contains x)).getD 0

def grundy : Nat → Partition → StateM (Std.HashMap (Nat × Partition) Nat) Nat
  | 0, _ => pure 0
  | fuel+1, p => do
    let memo ← get
    if let some v := memo[(fuel+1,p)]? then return v
    let vals ← (options p).mapM (grundy fuel)
    let ans := mex vals
    modify fun m => m.insert (fuel+1,p) ans
    return ans

def staircase (n : Nat) : Partition := ((List.range n).map (·+1)).reverse

def evalG (p : Partition) : Nat :=
  (grundy (p.length+(p.head?.getD 0)+1) p).run' {}

theorem paddedSmallCases :
  (List.range 7).map (fun i => evalG ((i+1)::staircase (i+1))) =
  [2,3,2,3,5,1,3] := by native_decide
#print axioms paddedSmallCases
end CRIM
