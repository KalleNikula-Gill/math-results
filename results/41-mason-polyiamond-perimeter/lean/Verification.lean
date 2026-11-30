import Std

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

namespace MasonPerimeter
abbrev Cell := Nat × Int × Int

def c12 : List Cell := [(1,0,0),(0,0,1),(1,-1,1),(0,-1,1),(1,-1,0),(0,-1,0),
    (1,-1,-1),(0,0,-1),(1,0,-1),(0,1,-1),(1,1,-1),(0,1,0)]
def c6 : List Cell := [(1,0,0),(0,0,1),(1,-1,1),(0,-1,1),(1,-1,0),(0,0,0)]
def translate (a : Nat) (v : Cell) : Cell := (v.1,v.2.1 + 5 * (a : Int),v.2.2)
def row (r : Int) : Cell := ((r % 2).toNat,r/2,0)
def neighbours (v : Cell) : List Cell :=
  let (s,x,y) := v
  let d : Int := if s = 0 then -1 else 1
  [(1-s,x,y),(1-s,x+d,y),(1-s,x,y+d)]

def copiesOf (C : List Cell) (n : Nat) := (List.range n).map (fun a => C.map (translate a))
def strips (n : Nat) (left right : Int) :=
  (List.range (n-1)).map fun (a : Nat) =>
    let l : Int := 10 * (a : Int) + right
    let r : Int := 10 * ((a+1 : Nat) : Int) + left
    (List.range (r-l+1).toNat).map (fun (j : Nat) => row (l+(j : Int)))
def tailCells (n : Nat) (right : Int) (k : Nat) :=
  (List.range (k+1)).map fun (j : Nat) => row (10 * ((n-1 : Nat) : Int)+right+(j : Int))
def board (C : List Cell) (n : Nat) (left right : Int) (k : Nat) : List Cell :=
  ((copiesOf C n).flatten ++ (strips n left right).flatten ++ tailCells n right k).eraseDups
def pairs {α : Type} (xs : List α) := xs.zip (xs.drop 1)
def cyclePairs (xs : List Cell) := pairs xs ++ [(xs.getLastD (0,0,0),xs.headD (0,0,0))]
def expected (C : List Cell) (n : Nat) (left right : Int) (k : Nat) : List (Cell × Cell) :=
  ((copiesOf C n).flatMap cyclePairs) ++
  ((strips n left right).flatMap pairs) ++ pairs (tailCells n right k)
def adjacentEdges (B : List Cell) : List (Cell × Cell) :=
  B.flatMap (fun a => ((neighbours a).filter (fun b => B.contains b)).map (a, ·))
def bothWays (L : List (Cell × Cell)) := L ++ L.map (fun (a,b) => (b,a))
def sameEdges (L R : List (Cell × Cell)) : Bool :=
  L.all R.contains && R.all L.contains && L.length == R.length
def p := board c12 7 (-2) 2 0
def q := board c6 8 (-1) 1 17
def count (bridges cycleLength copies : Nat) := 2^bridges * (2^cycleLength-cycleLength)^copies

theorem induced_adjacency :
    sameEdges (adjacentEdges p) (bothWays (expected c12 7 (-2) 2 0)) = true ∧
    sameEdges (adjacentEdges q) (bothWays (expected c6 8 (-1) 1 17)) = true := by
  native_decide

theorem exact_comparison :
    p.length = 114 ∧ q.length = 114 ∧
    (adjacentEdges p).length = 240 ∧ (adjacentEdges q).length = 242 ∧
    3*p.length - (adjacentEdges p).length = 102 ∧
    3*q.length - (adjacentEdges q).length = 100 ∧
    count 36 12 7 = 1302206856809000058989592724671299584 ∧
    count 73 6 8 = 1209521609596310360013888670266294272 ∧
    count 73 6 8 < count 36 12 7 := by native_decide

#print axioms induced_adjacency
#print axioms exact_comparison
end MasonPerimeter
