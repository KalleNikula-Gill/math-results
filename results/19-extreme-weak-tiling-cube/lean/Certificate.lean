import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace UnitCube
noncomputable section

abbrev Point := Int × Int × Int

def halfStarts : List Point :=
  [(0,1,2),(0,2,1),(0,2,3),(0,3,2),(1,0,2),(1,2,0),(2,0,0),
   (2,1,1),(2,1,3),(2,2,2),(2,3,1),(2,3,3),(3,0,2),(3,2,0)]

def period (p : Point) : Point := (p.1 % 4, p.2.1 % 4, p.2.2 % 4)

def twiceWeight (p : Point) : Nat :=
  if period p = (0,0,0) then 2 else if halfStarts.contains (period p) then 1 else 0

def sub (a b : Point) : Point := (a.1-b.1,a.2.1-b.2.1,a.2.2-b.2.2)

def offsets : List Point :=
  [(0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1)]

def starts (p : Point) : List Point := offsets.map (sub p)

def cover (p : Point) : Nat := ((starts p).map twiceWeight).sum

def residues : List Point :=
  [0,1,2,3].flatMap fun x => [0,1,2,3].flatMap fun y => [0,1,2,3].map fun z => (x,y,z)

theorem covering64 : residues.all (fun p => cover p == 2) = true := by native_decide

def literalCycle : List (Point × Point × Point) :=
  [((-4,-2,-3),(-4,-3,-2),(-4,-2,-2)),
   ((-4,-3,-2),(-5,-4,-2),(-4,-3,-2)),
   ((-5,-4,-2),(-4,-5,-2),(-4,-4,-2)),
   ((-4,-5,-2),(-3,-4,-2),(-3,-4,-2)),
   ((-3,-4,-2),(-2,-3,-3),(-2,-3,-2)),
   ((-2,-3,-3),(-3,-2,-4),(-2,-2,-3)),
   ((-3,-2,-4),(-4,-2,-3),(-3,-2,-3))]

def genuineEdge (e : Point × Point × Point) : Bool :=
  let (a,b,c) := e
  let positive := (starts c).filter (fun p => twiceWeight p > 0)
  a != b && positive.length == 2 && positive.contains a && positive.contains b &&
    twiceWeight a == 1 && twiceWeight b == 1

theorem oddCycle :
    literalCycle.length = 7 ∧ literalCycle.all genuineEdge = true ∧
    literalCycle.map (fun e => e.2.1) =
      (literalCycle.drop 1 ++ literalCycle.take 1).map Prod.fst := by native_decide

def tree : List (Point × Point) :=
 [((0,1,2),(0,2,1)),((0,1,2),(0,2,3)),((0,1,2),(1,0,2)),((0,1,2),(3,0,2)),
  ((0,2,1),(0,3,2)),((0,2,1),(1,2,0)),((0,2,1),(3,2,0)),
  ((1,0,2),(2,1,1)),((1,0,2),(2,1,3)),((1,0,2),(2,3,1)),((1,0,2),(2,3,3)),
  ((2,1,1),(2,0,0)),((2,1,1),(2,2,2))]

def neighbors (x : Point) : List Point :=
  tree.flatMap fun (a,b) => (if a = x then [b] else if b = x then [a] else [])

def reached : List Point :=
  (List.range 14).foldl (fun seen _ => (seen ++ seen.flatMap neighbors).eraseDups) [(0,1,2)]

def axisAdjacent (a b : Int) : Bool := (a-b) % 4 != 2
def liftable (a b : Point) : Bool :=
  axisAdjacent a.1 b.1 && axisAdjacent a.2.1 b.2.1 && axisAdjacent a.2.2 b.2.2

theorem connectedTree :
    reached.length = 14 ∧ halfStarts.all reached.contains = true ∧
      tree.all (fun (a,b) => halfStarts.contains a && halfStarts.contains b && liftable a b) = true := by
  native_decide

#print axioms covering64
#print axioms oddCycle
#print axioms connectedTree

theorem period_mem (p : Point) : period p ∈ residues := by
  rcases p with ⟨x,y,z⟩
  have hx : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
  have hz : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  simp only [period]
  rcases hx with h|h|h|h <;> rcases hy with h'|h'|h'|h' <;>
    rcases hz with h''|h''|h''|h'' <;> rw [h,h',h''] <;> decide

theorem weight_sub_period (p b : Point) :
    twiceWeight (sub (period p) b) = twiceWeight (sub p b) := by
  rcases p with ⟨x,y,z⟩
  rcases b with ⟨a,b,c⟩
  simp [twiceWeight,sub,period]

theorem cover_period (p : Point) : cover (period p) = cover p := by
  unfold cover starts
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  exact weight_sub_period p b

theorem everyHalfGridCell (p : Point) : cover p = 2 := by
  rw [← cover_period p]
  exact beq_iff_eq.mp (List.all_eq_true.mp covering64 (period p) (period_mem p))

#print axioms everyHalfGridCell

def add (a b : Point) : Point := (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)

def RealCover (W : Point → ℝ) : Prop :=
  ∀ c, ((starts c).map W).sum = 1

def Supported (W : Point → ℝ) : Prop :=
  ∀ p, twiceWeight p = 0 → W p = 0

def forced (p : Point) : ℝ :=
  if twiceWeight p = 2 then 1 else if twiceWeight p = 1 then 1/2 else 0

theorem translateSub (s c b : Point) : sub (add s c) b = add s (sub c b) := by
  rcases s with ⟨s1,s2,s3⟩
  rcases c with ⟨c1,c2,c3⟩
  rcases b with ⟨b1,b2,b3⟩
  simp only [sub,add,Int.add_sub_assoc]

theorem translatedCover {W : Point → ℝ} (hc : RealCover W) (s : Point) :
    RealCover (fun p => W (add s p)) := by
  intro c
  simpa only [starts,List.map_map,Function.comp_def,translateSub] using hc (add s c)

theorem periodTranslation {s p : Point} (h : period s = (0,0,0)) :
    period (add s p) = period p := by
  rcases s with ⟨s1,s2,s3⟩
  rcases p with ⟨p1,p2,p3⟩
  have h1 : s1 % 4 = 0 := congrArg Prod.fst h
  have h2 : s2 % 4 = 0 := congrArg (fun q => q.2.1) h
  have h3 : s3 % 4 = 0 := congrArg (fun q => q.2.2) h
  simp [period,add,Int.add_emod s1 p1 4,Int.add_emod s2 p2 4,Int.add_emod s3 p3 4,h1,h2,h3]

theorem translatedSupport {W : Point → ℝ} (hw : Supported W) {s : Point}
    (h : period s = (0,0,0)) : Supported (fun p => W (add s p)) := by
  intro p hp
  exact hw (add s p) (by simpa [twiceWeight,periodTranslation (p:=p) h] using hp)

theorem forcedAt0 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (0,0,0) = 1 := by
  have e0 := hc (0,0,0)
  change W (0,0,0) + (W (0,0,-1) + (W (0,-1,0) + (W (0,-1,-1) + (W (-1,0,0) + (W (-1,0,-1) + (W (-1,-1,0) + (W (-1,-1,-1) + 0))))))) = 1 at e0
  simp [hz (0,0,-1) (by decide), hz (0,-1,0) (by decide), hz (0,-1,-1) (by decide), hz (-1,0,0) (by decide), hz (-1,0,-1) (by decide), hz (-1,-1,0) (by decide), hz (-1,-1,-1) (by decide)] at e0
  linarith

theorem forcedAt1 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (0,1,2) = 1/2 := by
  have e0 := hc (0,2,2)
  change W (0,2,2) + (W (0,2,1) + (W (0,1,2) + (W (0,1,1) + (W (-1,2,2) + (W (-1,2,1) + (W (-1,1,2) + (W (-1,1,1) + 0))))))) = 1 at e0
  simp [hz (0,2,2) (by decide), hz (0,1,1) (by decide), hz (-1,2,2) (by decide), hz (-1,2,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide)] at e0
  have e1 := hc (0,1,2)
  change W (0,1,2) + (W (0,1,1) + (W (0,0,2) + (W (0,0,1) + (W (-1,1,2) + (W (-1,1,1) + (W (-1,0,2) + (W (-1,0,1) + 0))))))) = 1 at e1
  simp [hz (0,1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide), hz (-1,0,1) (by decide)] at e1
  have e2 := hc (0,0,2)
  change W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + (W (-1,0,2) + (W (-1,0,1) + (W (-1,-1,2) + (W (-1,-1,1) + 0))))))) = 1 at e2
  simp [hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide), hz (-1,0,1) (by decide), hz (-1,-1,2) (by decide), hz (-1,-1,1) (by decide)] at e2
  have e3 := hc (1,0,2)
  change W (1,0,2) + (W (1,0,1) + (W (1,-1,2) + (W (1,-1,1) + (W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + 0))))))) = 1 at e3
  simp [hz (1,0,1) (by decide), hz (1,-1,2) (by decide), hz (1,-1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide)] at e3
  have e4 := hc (2,1,2)
  change W (2,1,2) + (W (2,1,1) + (W (2,0,2) + (W (2,0,1) + (W (1,1,2) + (W (1,1,1) + (W (1,0,2) + (W (1,0,1) + 0))))))) = 1 at e4
  simp [hz (2,1,2) (by decide), hz (2,0,2) (by decide), hz (2,0,1) (by decide), hz (1,1,2) (by decide), hz (1,1,1) (by decide), hz (1,0,1) (by decide)] at e4
  have e5 := hc (2,2,1)
  change W (2,2,1) + (W (2,2,0) + (W (2,1,1) + (W (2,1,0) + (W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + 0))))))) = 1 at e5
  simp [hz (2,2,1) (by decide), hz (2,2,0) (by decide), hz (2,1,0) (by decide), hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide)] at e5
  have e6 := hc (1,2,1)
  change W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + (W (0,2,1) + (W (0,2,0) + (W (0,1,1) + (W (0,1,0) + 0))))))) = 1 at e6
  simp [hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide), hz (0,2,0) (by decide), hz (0,1,1) (by decide), hz (0,1,0) (by decide)] at e6
  linarith

theorem forcedAt2 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (0,2,1) = 1/2 := by
  have e0 := hc (0,2,2)
  change W (0,2,2) + (W (0,2,1) + (W (0,1,2) + (W (0,1,1) + (W (-1,2,2) + (W (-1,2,1) + (W (-1,1,2) + (W (-1,1,1) + 0))))))) = 1 at e0
  simp [hz (0,2,2) (by decide), hz (0,1,1) (by decide), hz (-1,2,2) (by decide), hz (-1,2,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide)] at e0
  have e1 := hc (0,1,2)
  change W (0,1,2) + (W (0,1,1) + (W (0,0,2) + (W (0,0,1) + (W (-1,1,2) + (W (-1,1,1) + (W (-1,0,2) + (W (-1,0,1) + 0))))))) = 1 at e1
  simp [hz (0,1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide), hz (-1,0,1) (by decide)] at e1
  have e2 := hc (0,0,2)
  change W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + (W (-1,0,2) + (W (-1,0,1) + (W (-1,-1,2) + (W (-1,-1,1) + 0))))))) = 1 at e2
  simp [hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide), hz (-1,0,1) (by decide), hz (-1,-1,2) (by decide), hz (-1,-1,1) (by decide)] at e2
  have e3 := hc (1,0,2)
  change W (1,0,2) + (W (1,0,1) + (W (1,-1,2) + (W (1,-1,1) + (W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + 0))))))) = 1 at e3
  simp [hz (1,0,1) (by decide), hz (1,-1,2) (by decide), hz (1,-1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide)] at e3
  have e4 := hc (2,1,2)
  change W (2,1,2) + (W (2,1,1) + (W (2,0,2) + (W (2,0,1) + (W (1,1,2) + (W (1,1,1) + (W (1,0,2) + (W (1,0,1) + 0))))))) = 1 at e4
  simp [hz (2,1,2) (by decide), hz (2,0,2) (by decide), hz (2,0,1) (by decide), hz (1,1,2) (by decide), hz (1,1,1) (by decide), hz (1,0,1) (by decide)] at e4
  have e5 := hc (2,2,1)
  change W (2,2,1) + (W (2,2,0) + (W (2,1,1) + (W (2,1,0) + (W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + 0))))))) = 1 at e5
  simp [hz (2,2,1) (by decide), hz (2,2,0) (by decide), hz (2,1,0) (by decide), hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide)] at e5
  have e6 := hc (1,2,1)
  change W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + (W (0,2,1) + (W (0,2,0) + (W (0,1,1) + (W (0,1,0) + 0))))))) = 1 at e6
  simp [hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide), hz (0,2,0) (by decide), hz (0,1,1) (by decide), hz (0,1,0) (by decide)] at e6
  linarith

theorem forcedAt3 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (0,2,3) = 1/2 := by
  have e0 := hc (0,2,3)
  change W (0,2,3) + (W (0,2,2) + (W (0,1,3) + (W (0,1,2) + (W (-1,2,3) + (W (-1,2,2) + (W (-1,1,3) + (W (-1,1,2) + 0))))))) = 1 at e0
  simp [hz (0,2,2) (by decide), hz (0,1,3) (by decide), hz (-1,2,3) (by decide), hz (-1,2,2) (by decide), hz (-1,1,3) (by decide), hz (-1,1,2) (by decide)] at e0
  have e1 := hc (0,2,2)
  change W (0,2,2) + (W (0,2,1) + (W (0,1,2) + (W (0,1,1) + (W (-1,2,2) + (W (-1,2,1) + (W (-1,1,2) + (W (-1,1,1) + 0))))))) = 1 at e1
  simp [hz (0,2,2) (by decide), hz (0,1,1) (by decide), hz (-1,2,2) (by decide), hz (-1,2,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide)] at e1
  have e2 := hc (0,1,2)
  change W (0,1,2) + (W (0,1,1) + (W (0,0,2) + (W (0,0,1) + (W (-1,1,2) + (W (-1,1,1) + (W (-1,0,2) + (W (-1,0,1) + 0))))))) = 1 at e2
  simp [hz (0,1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide), hz (-1,0,1) (by decide)] at e2
  have e3 := hc (0,0,2)
  change W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + (W (-1,0,2) + (W (-1,0,1) + (W (-1,-1,2) + (W (-1,-1,1) + 0))))))) = 1 at e3
  simp [hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide), hz (-1,0,1) (by decide), hz (-1,-1,2) (by decide), hz (-1,-1,1) (by decide)] at e3
  have e4 := hc (1,0,2)
  change W (1,0,2) + (W (1,0,1) + (W (1,-1,2) + (W (1,-1,1) + (W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + 0))))))) = 1 at e4
  simp [hz (1,0,1) (by decide), hz (1,-1,2) (by decide), hz (1,-1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide)] at e4
  have e5 := hc (2,1,2)
  change W (2,1,2) + (W (2,1,1) + (W (2,0,2) + (W (2,0,1) + (W (1,1,2) + (W (1,1,1) + (W (1,0,2) + (W (1,0,1) + 0))))))) = 1 at e5
  simp [hz (2,1,2) (by decide), hz (2,0,2) (by decide), hz (2,0,1) (by decide), hz (1,1,2) (by decide), hz (1,1,1) (by decide), hz (1,0,1) (by decide)] at e5
  have e6 := hc (2,2,1)
  change W (2,2,1) + (W (2,2,0) + (W (2,1,1) + (W (2,1,0) + (W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + 0))))))) = 1 at e6
  simp [hz (2,2,1) (by decide), hz (2,2,0) (by decide), hz (2,1,0) (by decide), hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide)] at e6
  have e7 := hc (1,2,1)
  change W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + (W (0,2,1) + (W (0,2,0) + (W (0,1,1) + (W (0,1,0) + 0))))))) = 1 at e7
  simp [hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide), hz (0,2,0) (by decide), hz (0,1,1) (by decide), hz (0,1,0) (by decide)] at e7
  linarith

theorem forcedAt4 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (0,3,2) = 1/2 := by
  have e0 := hc (0,3,2)
  change W (0,3,2) + (W (0,3,1) + (W (0,2,2) + (W (0,2,1) + (W (-1,3,2) + (W (-1,3,1) + (W (-1,2,2) + (W (-1,2,1) + 0))))))) = 1 at e0
  simp [hz (0,3,1) (by decide), hz (0,2,2) (by decide), hz (-1,3,2) (by decide), hz (-1,3,1) (by decide), hz (-1,2,2) (by decide), hz (-1,2,1) (by decide)] at e0
  have e1 := hc (0,2,2)
  change W (0,2,2) + (W (0,2,1) + (W (0,1,2) + (W (0,1,1) + (W (-1,2,2) + (W (-1,2,1) + (W (-1,1,2) + (W (-1,1,1) + 0))))))) = 1 at e1
  simp [hz (0,2,2) (by decide), hz (0,1,1) (by decide), hz (-1,2,2) (by decide), hz (-1,2,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide)] at e1
  have e2 := hc (0,1,2)
  change W (0,1,2) + (W (0,1,1) + (W (0,0,2) + (W (0,0,1) + (W (-1,1,2) + (W (-1,1,1) + (W (-1,0,2) + (W (-1,0,1) + 0))))))) = 1 at e2
  simp [hz (0,1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide), hz (-1,0,1) (by decide)] at e2
  have e3 := hc (0,0,2)
  change W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + (W (-1,0,2) + (W (-1,0,1) + (W (-1,-1,2) + (W (-1,-1,1) + 0))))))) = 1 at e3
  simp [hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide), hz (-1,0,1) (by decide), hz (-1,-1,2) (by decide), hz (-1,-1,1) (by decide)] at e3
  have e4 := hc (1,0,2)
  change W (1,0,2) + (W (1,0,1) + (W (1,-1,2) + (W (1,-1,1) + (W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + 0))))))) = 1 at e4
  simp [hz (1,0,1) (by decide), hz (1,-1,2) (by decide), hz (1,-1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide)] at e4
  have e5 := hc (2,1,2)
  change W (2,1,2) + (W (2,1,1) + (W (2,0,2) + (W (2,0,1) + (W (1,1,2) + (W (1,1,1) + (W (1,0,2) + (W (1,0,1) + 0))))))) = 1 at e5
  simp [hz (2,1,2) (by decide), hz (2,0,2) (by decide), hz (2,0,1) (by decide), hz (1,1,2) (by decide), hz (1,1,1) (by decide), hz (1,0,1) (by decide)] at e5
  have e6 := hc (2,2,1)
  change W (2,2,1) + (W (2,2,0) + (W (2,1,1) + (W (2,1,0) + (W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + 0))))))) = 1 at e6
  simp [hz (2,2,1) (by decide), hz (2,2,0) (by decide), hz (2,1,0) (by decide), hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide)] at e6
  have e7 := hc (1,2,1)
  change W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + (W (0,2,1) + (W (0,2,0) + (W (0,1,1) + (W (0,1,0) + 0))))))) = 1 at e7
  simp [hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide), hz (0,2,0) (by decide), hz (0,1,1) (by decide), hz (0,1,0) (by decide)] at e7
  linarith

theorem forcedAt5 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (1,0,2) = 1/2 := by
  have e0 := hc (1,0,2)
  change W (1,0,2) + (W (1,0,1) + (W (1,-1,2) + (W (1,-1,1) + (W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + 0))))))) = 1 at e0
  simp [hz (1,0,1) (by decide), hz (1,-1,2) (by decide), hz (1,-1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide)] at e0
  have e1 := hc (0,-1,2)
  change W (0,-1,2) + (W (0,-1,1) + (W (0,-2,2) + (W (0,-2,1) + (W (-1,-1,2) + (W (-1,-1,1) + (W (-1,-2,2) + (W (-1,-2,1) + 0))))))) = 1 at e1
  simp [hz (0,-1,1) (by decide), hz (0,-2,2) (by decide), hz (-1,-1,2) (by decide), hz (-1,-1,1) (by decide), hz (-1,-2,2) (by decide), hz (-1,-2,1) (by decide)] at e1
  have e2 := hc (0,-2,2)
  change W (0,-2,2) + (W (0,-2,1) + (W (0,-3,2) + (W (0,-3,1) + (W (-1,-2,2) + (W (-1,-2,1) + (W (-1,-3,2) + (W (-1,-3,1) + 0))))))) = 1 at e2
  simp [hz (0,-2,2) (by decide), hz (0,-3,1) (by decide), hz (-1,-2,2) (by decide), hz (-1,-2,1) (by decide), hz (-1,-3,2) (by decide), hz (-1,-3,1) (by decide)] at e2
  have e3 := hc (0,-3,2)
  change W (0,-3,2) + (W (0,-3,1) + (W (0,-4,2) + (W (0,-4,1) + (W (-1,-3,2) + (W (-1,-3,1) + (W (-1,-4,2) + (W (-1,-4,1) + 0))))))) = 1 at e3
  simp [hz (0,-3,1) (by decide), hz (0,-4,2) (by decide), hz (0,-4,1) (by decide), hz (-1,-3,2) (by decide), hz (-1,-3,1) (by decide), hz (-1,-4,1) (by decide)] at e3
  have e4 := hc (0,-4,2)
  change W (0,-4,2) + (W (0,-4,1) + (W (0,-5,2) + (W (0,-5,1) + (W (-1,-4,2) + (W (-1,-4,1) + (W (-1,-5,2) + (W (-1,-5,1) + 0))))))) = 1 at e4
  simp [hz (0,-4,2) (by decide), hz (0,-4,1) (by decide), hz (0,-5,1) (by decide), hz (-1,-4,1) (by decide), hz (-1,-5,2) (by decide), hz (-1,-5,1) (by decide)] at e4
  have e5 := hc (1,-4,2)
  change W (1,-4,2) + (W (1,-4,1) + (W (1,-5,2) + (W (1,-5,1) + (W (0,-4,2) + (W (0,-4,1) + (W (0,-5,2) + (W (0,-5,1) + 0))))))) = 1 at e5
  simp [hz (1,-4,1) (by decide), hz (1,-5,2) (by decide), hz (1,-5,1) (by decide), hz (0,-4,2) (by decide), hz (0,-4,1) (by decide), hz (0,-5,1) (by decide)] at e5
  have e6 := hc (2,-3,2)
  change W (2,-3,2) + (W (2,-3,1) + (W (2,-4,2) + (W (2,-4,1) + (W (1,-3,2) + (W (1,-3,1) + (W (1,-4,2) + (W (1,-4,1) + 0))))))) = 1 at e6
  simp [hz (2,-3,2) (by decide), hz (2,-4,2) (by decide), hz (2,-4,1) (by decide), hz (1,-3,2) (by decide), hz (1,-3,1) (by decide), hz (1,-4,1) (by decide)] at e6
  have e7 := hc (2,-2,1)
  change W (2,-2,1) + (W (2,-2,0) + (W (2,-3,1) + (W (2,-3,0) + (W (1,-2,1) + (W (1,-2,0) + (W (1,-3,1) + (W (1,-3,0) + 0))))))) = 1 at e7
  simp [hz (2,-2,1) (by decide), hz (2,-2,0) (by decide), hz (2,-3,0) (by decide), hz (1,-2,1) (by decide), hz (1,-3,1) (by decide), hz (1,-3,0) (by decide)] at e7
  have e8 := hc (1,-2,1)
  change W (1,-2,1) + (W (1,-2,0) + (W (1,-3,1) + (W (1,-3,0) + (W (0,-2,1) + (W (0,-2,0) + (W (0,-3,1) + (W (0,-3,0) + 0))))))) = 1 at e8
  simp [hz (1,-2,1) (by decide), hz (1,-3,1) (by decide), hz (1,-3,0) (by decide), hz (0,-2,0) (by decide), hz (0,-3,1) (by decide), hz (0,-3,0) (by decide)] at e8
  linarith

theorem forcedAt6 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (1,2,0) = 1/2 := by
  have e0 := hc (1,2,1)
  change W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + (W (0,2,1) + (W (0,2,0) + (W (0,1,1) + (W (0,1,0) + 0))))))) = 1 at e0
  simp [hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide), hz (0,2,0) (by decide), hz (0,1,1) (by decide), hz (0,1,0) (by decide)] at e0
  have e1 := hc (0,2,2)
  change W (0,2,2) + (W (0,2,1) + (W (0,1,2) + (W (0,1,1) + (W (-1,2,2) + (W (-1,2,1) + (W (-1,1,2) + (W (-1,1,1) + 0))))))) = 1 at e1
  simp [hz (0,2,2) (by decide), hz (0,1,1) (by decide), hz (-1,2,2) (by decide), hz (-1,2,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide)] at e1
  have e2 := hc (0,1,2)
  change W (0,1,2) + (W (0,1,1) + (W (0,0,2) + (W (0,0,1) + (W (-1,1,2) + (W (-1,1,1) + (W (-1,0,2) + (W (-1,0,1) + 0))))))) = 1 at e2
  simp [hz (0,1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide), hz (-1,0,1) (by decide)] at e2
  have e3 := hc (0,0,2)
  change W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + (W (-1,0,2) + (W (-1,0,1) + (W (-1,-1,2) + (W (-1,-1,1) + 0))))))) = 1 at e3
  simp [hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide), hz (-1,0,1) (by decide), hz (-1,-1,2) (by decide), hz (-1,-1,1) (by decide)] at e3
  have e4 := hc (1,0,2)
  change W (1,0,2) + (W (1,0,1) + (W (1,-1,2) + (W (1,-1,1) + (W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + 0))))))) = 1 at e4
  simp [hz (1,0,1) (by decide), hz (1,-1,2) (by decide), hz (1,-1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide)] at e4
  have e5 := hc (2,1,2)
  change W (2,1,2) + (W (2,1,1) + (W (2,0,2) + (W (2,0,1) + (W (1,1,2) + (W (1,1,1) + (W (1,0,2) + (W (1,0,1) + 0))))))) = 1 at e5
  simp [hz (2,1,2) (by decide), hz (2,0,2) (by decide), hz (2,0,1) (by decide), hz (1,1,2) (by decide), hz (1,1,1) (by decide), hz (1,0,1) (by decide)] at e5
  have e6 := hc (2,2,1)
  change W (2,2,1) + (W (2,2,0) + (W (2,1,1) + (W (2,1,0) + (W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + 0))))))) = 1 at e6
  simp [hz (2,2,1) (by decide), hz (2,2,0) (by decide), hz (2,1,0) (by decide), hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide)] at e6
  linarith

theorem forcedAt7 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (2,0,0) = 1/2 := by
  have e0 := hc (2,0,0)
  change W (2,0,0) + (W (2,0,-1) + (W (2,-1,0) + (W (2,-1,-1) + (W (1,0,0) + (W (1,0,-1) + (W (1,-1,0) + (W (1,-1,-1) + 0))))))) = 1 at e0
  simp [hz (2,0,-1) (by decide), hz (2,-1,0) (by decide), hz (1,0,0) (by decide), hz (1,0,-1) (by decide), hz (1,-1,0) (by decide), hz (1,-1,-1) (by decide)] at e0
  have e1 := hc (2,-1,0)
  change W (2,-1,0) + (W (2,-1,-1) + (W (2,-2,0) + (W (2,-2,-1) + (W (1,-1,0) + (W (1,-1,-1) + (W (1,-2,0) + (W (1,-2,-1) + 0))))))) = 1 at e1
  simp [hz (2,-1,0) (by decide), hz (2,-2,0) (by decide), hz (2,-2,-1) (by decide), hz (1,-1,0) (by decide), hz (1,-1,-1) (by decide), hz (1,-2,-1) (by decide)] at e1
  have e2 := hc (1,-2,1)
  change W (1,-2,1) + (W (1,-2,0) + (W (1,-3,1) + (W (1,-3,0) + (W (0,-2,1) + (W (0,-2,0) + (W (0,-3,1) + (W (0,-3,0) + 0))))))) = 1 at e2
  simp [hz (1,-2,1) (by decide), hz (1,-3,1) (by decide), hz (1,-3,0) (by decide), hz (0,-2,0) (by decide), hz (0,-3,1) (by decide), hz (0,-3,0) (by decide)] at e2
  have e3 := hc (0,-2,2)
  change W (0,-2,2) + (W (0,-2,1) + (W (0,-3,2) + (W (0,-3,1) + (W (-1,-2,2) + (W (-1,-2,1) + (W (-1,-3,2) + (W (-1,-3,1) + 0))))))) = 1 at e3
  simp [hz (0,-2,2) (by decide), hz (0,-3,1) (by decide), hz (-1,-2,2) (by decide), hz (-1,-2,1) (by decide), hz (-1,-3,2) (by decide), hz (-1,-3,1) (by decide)] at e3
  have e4 := hc (0,-3,2)
  change W (0,-3,2) + (W (0,-3,1) + (W (0,-4,2) + (W (0,-4,1) + (W (-1,-3,2) + (W (-1,-3,1) + (W (-1,-4,2) + (W (-1,-4,1) + 0))))))) = 1 at e4
  simp [hz (0,-3,1) (by decide), hz (0,-4,2) (by decide), hz (0,-4,1) (by decide), hz (-1,-3,2) (by decide), hz (-1,-3,1) (by decide), hz (-1,-4,1) (by decide)] at e4
  have e5 := hc (0,-4,2)
  change W (0,-4,2) + (W (0,-4,1) + (W (0,-5,2) + (W (0,-5,1) + (W (-1,-4,2) + (W (-1,-4,1) + (W (-1,-5,2) + (W (-1,-5,1) + 0))))))) = 1 at e5
  simp [hz (0,-4,2) (by decide), hz (0,-4,1) (by decide), hz (0,-5,1) (by decide), hz (-1,-4,1) (by decide), hz (-1,-5,2) (by decide), hz (-1,-5,1) (by decide)] at e5
  have e6 := hc (1,-4,2)
  change W (1,-4,2) + (W (1,-4,1) + (W (1,-5,2) + (W (1,-5,1) + (W (0,-4,2) + (W (0,-4,1) + (W (0,-5,2) + (W (0,-5,1) + 0))))))) = 1 at e6
  simp [hz (1,-4,1) (by decide), hz (1,-5,2) (by decide), hz (1,-5,1) (by decide), hz (0,-4,2) (by decide), hz (0,-4,1) (by decide), hz (0,-5,1) (by decide)] at e6
  have e7 := hc (2,-3,2)
  change W (2,-3,2) + (W (2,-3,1) + (W (2,-4,2) + (W (2,-4,1) + (W (1,-3,2) + (W (1,-3,1) + (W (1,-4,2) + (W (1,-4,1) + 0))))))) = 1 at e7
  simp [hz (2,-3,2) (by decide), hz (2,-4,2) (by decide), hz (2,-4,1) (by decide), hz (1,-3,2) (by decide), hz (1,-3,1) (by decide), hz (1,-4,1) (by decide)] at e7
  have e8 := hc (2,-2,1)
  change W (2,-2,1) + (W (2,-2,0) + (W (2,-3,1) + (W (2,-3,0) + (W (1,-2,1) + (W (1,-2,0) + (W (1,-3,1) + (W (1,-3,0) + 0))))))) = 1 at e8
  simp [hz (2,-2,1) (by decide), hz (2,-2,0) (by decide), hz (2,-3,0) (by decide), hz (1,-2,1) (by decide), hz (1,-3,1) (by decide), hz (1,-3,0) (by decide)] at e8
  linarith

theorem forcedAt8 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (2,1,1) = 1/2 := by
  have e0 := hc (2,2,1)
  change W (2,2,1) + (W (2,2,0) + (W (2,1,1) + (W (2,1,0) + (W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + 0))))))) = 1 at e0
  simp [hz (2,2,1) (by decide), hz (2,2,0) (by decide), hz (2,1,0) (by decide), hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide)] at e0
  have e1 := hc (1,2,1)
  change W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + (W (0,2,1) + (W (0,2,0) + (W (0,1,1) + (W (0,1,0) + 0))))))) = 1 at e1
  simp [hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide), hz (0,2,0) (by decide), hz (0,1,1) (by decide), hz (0,1,0) (by decide)] at e1
  have e2 := hc (0,2,2)
  change W (0,2,2) + (W (0,2,1) + (W (0,1,2) + (W (0,1,1) + (W (-1,2,2) + (W (-1,2,1) + (W (-1,1,2) + (W (-1,1,1) + 0))))))) = 1 at e2
  simp [hz (0,2,2) (by decide), hz (0,1,1) (by decide), hz (-1,2,2) (by decide), hz (-1,2,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide)] at e2
  have e3 := hc (0,1,2)
  change W (0,1,2) + (W (0,1,1) + (W (0,0,2) + (W (0,0,1) + (W (-1,1,2) + (W (-1,1,1) + (W (-1,0,2) + (W (-1,0,1) + 0))))))) = 1 at e3
  simp [hz (0,1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide), hz (-1,0,1) (by decide)] at e3
  have e4 := hc (0,0,2)
  change W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + (W (-1,0,2) + (W (-1,0,1) + (W (-1,-1,2) + (W (-1,-1,1) + 0))))))) = 1 at e4
  simp [hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide), hz (-1,0,1) (by decide), hz (-1,-1,2) (by decide), hz (-1,-1,1) (by decide)] at e4
  have e5 := hc (1,0,2)
  change W (1,0,2) + (W (1,0,1) + (W (1,-1,2) + (W (1,-1,1) + (W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + 0))))))) = 1 at e5
  simp [hz (1,0,1) (by decide), hz (1,-1,2) (by decide), hz (1,-1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide)] at e5
  have e6 := hc (2,1,2)
  change W (2,1,2) + (W (2,1,1) + (W (2,0,2) + (W (2,0,1) + (W (1,1,2) + (W (1,1,1) + (W (1,0,2) + (W (1,0,1) + 0))))))) = 1 at e6
  simp [hz (2,1,2) (by decide), hz (2,0,2) (by decide), hz (2,0,1) (by decide), hz (1,1,2) (by decide), hz (1,1,1) (by decide), hz (1,0,1) (by decide)] at e6
  linarith

theorem forcedAt9 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (2,1,3) = 1/2 := by
  have e0 := hc (2,2,4)
  change W (2,2,4) + (W (2,2,3) + (W (2,1,4) + (W (2,1,3) + (W (1,2,4) + (W (1,2,3) + (W (1,1,4) + (W (1,1,3) + 0))))))) = 1 at e0
  simp [hz (2,2,4) (by decide), hz (2,2,3) (by decide), hz (2,1,4) (by decide), hz (1,2,3) (by decide), hz (1,1,4) (by decide), hz (1,1,3) (by decide)] at e0
  have e1 := hc (1,2,5)
  change W (1,2,5) + (W (1,2,4) + (W (1,1,5) + (W (1,1,4) + (W (0,2,5) + (W (0,2,4) + (W (0,1,5) + (W (0,1,4) + 0))))))) = 1 at e1
  simp [hz (1,2,5) (by decide), hz (1,1,5) (by decide), hz (1,1,4) (by decide), hz (0,2,4) (by decide), hz (0,1,5) (by decide), hz (0,1,4) (by decide)] at e1
  have e2 := hc (0,2,6)
  change W (0,2,6) + (W (0,2,5) + (W (0,1,6) + (W (0,1,5) + (W (-1,2,6) + (W (-1,2,5) + (W (-1,1,6) + (W (-1,1,5) + 0))))))) = 1 at e2
  simp [hz (0,2,6) (by decide), hz (0,1,5) (by decide), hz (-1,2,6) (by decide), hz (-1,2,5) (by decide), hz (-1,1,6) (by decide), hz (-1,1,5) (by decide)] at e2
  have e3 := hc (0,1,6)
  change W (0,1,6) + (W (0,1,5) + (W (0,0,6) + (W (0,0,5) + (W (-1,1,6) + (W (-1,1,5) + (W (-1,0,6) + (W (-1,0,5) + 0))))))) = 1 at e3
  simp [hz (0,1,5) (by decide), hz (0,0,6) (by decide), hz (0,0,5) (by decide), hz (-1,1,6) (by decide), hz (-1,1,5) (by decide), hz (-1,0,5) (by decide)] at e3
  have e4 := hc (0,0,6)
  change W (0,0,6) + (W (0,0,5) + (W (0,-1,6) + (W (0,-1,5) + (W (-1,0,6) + (W (-1,0,5) + (W (-1,-1,6) + (W (-1,-1,5) + 0))))))) = 1 at e4
  simp [hz (0,0,6) (by decide), hz (0,0,5) (by decide), hz (0,-1,5) (by decide), hz (-1,0,5) (by decide), hz (-1,-1,6) (by decide), hz (-1,-1,5) (by decide)] at e4
  have e5 := hc (1,0,6)
  change W (1,0,6) + (W (1,0,5) + (W (1,-1,6) + (W (1,-1,5) + (W (0,0,6) + (W (0,0,5) + (W (0,-1,6) + (W (0,-1,5) + 0))))))) = 1 at e5
  simp [hz (1,0,5) (by decide), hz (1,-1,6) (by decide), hz (1,-1,5) (by decide), hz (0,0,6) (by decide), hz (0,0,5) (by decide), hz (0,-1,5) (by decide)] at e5
  have e6 := hc (2,1,6)
  change W (2,1,6) + (W (2,1,5) + (W (2,0,6) + (W (2,0,5) + (W (1,1,6) + (W (1,1,5) + (W (1,0,6) + (W (1,0,5) + 0))))))) = 1 at e6
  simp [hz (2,1,6) (by decide), hz (2,0,6) (by decide), hz (2,0,5) (by decide), hz (1,1,6) (by decide), hz (1,1,5) (by decide), hz (1,0,5) (by decide)] at e6
  have e7 := hc (2,2,5)
  change W (2,2,5) + (W (2,2,4) + (W (2,1,5) + (W (2,1,4) + (W (1,2,5) + (W (1,2,4) + (W (1,1,5) + (W (1,1,4) + 0))))))) = 1 at e7
  simp [hz (2,2,5) (by decide), hz (2,2,4) (by decide), hz (2,1,4) (by decide), hz (1,2,5) (by decide), hz (1,1,5) (by decide), hz (1,1,4) (by decide)] at e7
  linarith

theorem forcedAt10 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (2,2,2) = 1/2 := by
  have e0 := hc (2,2,2)
  change W (2,2,2) + (W (2,2,1) + (W (2,1,2) + (W (2,1,1) + (W (1,2,2) + (W (1,2,1) + (W (1,1,2) + (W (1,1,1) + 0))))))) = 1 at e0
  simp [hz (2,2,1) (by decide), hz (2,1,2) (by decide), hz (1,2,2) (by decide), hz (1,2,1) (by decide), hz (1,1,2) (by decide), hz (1,1,1) (by decide)] at e0
  have e1 := hc (2,2,1)
  change W (2,2,1) + (W (2,2,0) + (W (2,1,1) + (W (2,1,0) + (W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + 0))))))) = 1 at e1
  simp [hz (2,2,1) (by decide), hz (2,2,0) (by decide), hz (2,1,0) (by decide), hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide)] at e1
  have e2 := hc (1,2,1)
  change W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + (W (0,2,1) + (W (0,2,0) + (W (0,1,1) + (W (0,1,0) + 0))))))) = 1 at e2
  simp [hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide), hz (0,2,0) (by decide), hz (0,1,1) (by decide), hz (0,1,0) (by decide)] at e2
  have e3 := hc (0,2,2)
  change W (0,2,2) + (W (0,2,1) + (W (0,1,2) + (W (0,1,1) + (W (-1,2,2) + (W (-1,2,1) + (W (-1,1,2) + (W (-1,1,1) + 0))))))) = 1 at e3
  simp [hz (0,2,2) (by decide), hz (0,1,1) (by decide), hz (-1,2,2) (by decide), hz (-1,2,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide)] at e3
  have e4 := hc (0,1,2)
  change W (0,1,2) + (W (0,1,1) + (W (0,0,2) + (W (0,0,1) + (W (-1,1,2) + (W (-1,1,1) + (W (-1,0,2) + (W (-1,0,1) + 0))))))) = 1 at e4
  simp [hz (0,1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide), hz (-1,0,1) (by decide)] at e4
  have e5 := hc (0,0,2)
  change W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + (W (-1,0,2) + (W (-1,0,1) + (W (-1,-1,2) + (W (-1,-1,1) + 0))))))) = 1 at e5
  simp [hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide), hz (-1,0,1) (by decide), hz (-1,-1,2) (by decide), hz (-1,-1,1) (by decide)] at e5
  have e6 := hc (1,0,2)
  change W (1,0,2) + (W (1,0,1) + (W (1,-1,2) + (W (1,-1,1) + (W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + 0))))))) = 1 at e6
  simp [hz (1,0,1) (by decide), hz (1,-1,2) (by decide), hz (1,-1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide)] at e6
  have e7 := hc (2,1,2)
  change W (2,1,2) + (W (2,1,1) + (W (2,0,2) + (W (2,0,1) + (W (1,1,2) + (W (1,1,1) + (W (1,0,2) + (W (1,0,1) + 0))))))) = 1 at e7
  simp [hz (2,1,2) (by decide), hz (2,0,2) (by decide), hz (2,0,1) (by decide), hz (1,1,2) (by decide), hz (1,1,1) (by decide), hz (1,0,1) (by decide)] at e7
  linarith

theorem forcedAt11 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (2,3,1) = 1/2 := by
  have e0 := hc (2,3,1)
  change W (2,3,1) + (W (2,3,0) + (W (2,2,1) + (W (2,2,0) + (W (1,3,1) + (W (1,3,0) + (W (1,2,1) + (W (1,2,0) + 0))))))) = 1 at e0
  simp [hz (2,3,0) (by decide), hz (2,2,1) (by decide), hz (2,2,0) (by decide), hz (1,3,1) (by decide), hz (1,3,0) (by decide), hz (1,2,1) (by decide)] at e0
  have e1 := hc (1,2,1)
  change W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + (W (0,2,1) + (W (0,2,0) + (W (0,1,1) + (W (0,1,0) + 0))))))) = 1 at e1
  simp [hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide), hz (0,2,0) (by decide), hz (0,1,1) (by decide), hz (0,1,0) (by decide)] at e1
  have e2 := hc (0,2,2)
  change W (0,2,2) + (W (0,2,1) + (W (0,1,2) + (W (0,1,1) + (W (-1,2,2) + (W (-1,2,1) + (W (-1,1,2) + (W (-1,1,1) + 0))))))) = 1 at e2
  simp [hz (0,2,2) (by decide), hz (0,1,1) (by decide), hz (-1,2,2) (by decide), hz (-1,2,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide)] at e2
  have e3 := hc (0,1,2)
  change W (0,1,2) + (W (0,1,1) + (W (0,0,2) + (W (0,0,1) + (W (-1,1,2) + (W (-1,1,1) + (W (-1,0,2) + (W (-1,0,1) + 0))))))) = 1 at e3
  simp [hz (0,1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (-1,1,2) (by decide), hz (-1,1,1) (by decide), hz (-1,0,1) (by decide)] at e3
  have e4 := hc (0,0,2)
  change W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + (W (-1,0,2) + (W (-1,0,1) + (W (-1,-1,2) + (W (-1,-1,1) + 0))))))) = 1 at e4
  simp [hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide), hz (-1,0,1) (by decide), hz (-1,-1,2) (by decide), hz (-1,-1,1) (by decide)] at e4
  have e5 := hc (1,0,2)
  change W (1,0,2) + (W (1,0,1) + (W (1,-1,2) + (W (1,-1,1) + (W (0,0,2) + (W (0,0,1) + (W (0,-1,2) + (W (0,-1,1) + 0))))))) = 1 at e5
  simp [hz (1,0,1) (by decide), hz (1,-1,2) (by decide), hz (1,-1,1) (by decide), hz (0,0,2) (by decide), hz (0,0,1) (by decide), hz (0,-1,1) (by decide)] at e5
  have e6 := hc (2,1,2)
  change W (2,1,2) + (W (2,1,1) + (W (2,0,2) + (W (2,0,1) + (W (1,1,2) + (W (1,1,1) + (W (1,0,2) + (W (1,0,1) + 0))))))) = 1 at e6
  simp [hz (2,1,2) (by decide), hz (2,0,2) (by decide), hz (2,0,1) (by decide), hz (1,1,2) (by decide), hz (1,1,1) (by decide), hz (1,0,1) (by decide)] at e6
  have e7 := hc (2,2,1)
  change W (2,2,1) + (W (2,2,0) + (W (2,1,1) + (W (2,1,0) + (W (1,2,1) + (W (1,2,0) + (W (1,1,1) + (W (1,1,0) + 0))))))) = 1 at e7
  simp [hz (2,2,1) (by decide), hz (2,2,0) (by decide), hz (2,1,0) (by decide), hz (1,2,1) (by decide), hz (1,1,1) (by decide), hz (1,1,0) (by decide)] at e7
  linarith

theorem forcedAt12 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (2,3,3) = 1/2 := by
  have e0 := hc (2,3,4)
  change W (2,3,4) + (W (2,3,3) + (W (2,2,4) + (W (2,2,3) + (W (1,3,4) + (W (1,3,3) + (W (1,2,4) + (W (1,2,3) + 0))))))) = 1 at e0
  simp [hz (2,3,4) (by decide), hz (2,2,4) (by decide), hz (2,2,3) (by decide), hz (1,3,4) (by decide), hz (1,3,3) (by decide), hz (1,2,3) (by decide)] at e0
  have e1 := hc (1,2,5)
  change W (1,2,5) + (W (1,2,4) + (W (1,1,5) + (W (1,1,4) + (W (0,2,5) + (W (0,2,4) + (W (0,1,5) + (W (0,1,4) + 0))))))) = 1 at e1
  simp [hz (1,2,5) (by decide), hz (1,1,5) (by decide), hz (1,1,4) (by decide), hz (0,2,4) (by decide), hz (0,1,5) (by decide), hz (0,1,4) (by decide)] at e1
  have e2 := hc (0,2,6)
  change W (0,2,6) + (W (0,2,5) + (W (0,1,6) + (W (0,1,5) + (W (-1,2,6) + (W (-1,2,5) + (W (-1,1,6) + (W (-1,1,5) + 0))))))) = 1 at e2
  simp [hz (0,2,6) (by decide), hz (0,1,5) (by decide), hz (-1,2,6) (by decide), hz (-1,2,5) (by decide), hz (-1,1,6) (by decide), hz (-1,1,5) (by decide)] at e2
  have e3 := hc (0,1,6)
  change W (0,1,6) + (W (0,1,5) + (W (0,0,6) + (W (0,0,5) + (W (-1,1,6) + (W (-1,1,5) + (W (-1,0,6) + (W (-1,0,5) + 0))))))) = 1 at e3
  simp [hz (0,1,5) (by decide), hz (0,0,6) (by decide), hz (0,0,5) (by decide), hz (-1,1,6) (by decide), hz (-1,1,5) (by decide), hz (-1,0,5) (by decide)] at e3
  have e4 := hc (0,0,6)
  change W (0,0,6) + (W (0,0,5) + (W (0,-1,6) + (W (0,-1,5) + (W (-1,0,6) + (W (-1,0,5) + (W (-1,-1,6) + (W (-1,-1,5) + 0))))))) = 1 at e4
  simp [hz (0,0,6) (by decide), hz (0,0,5) (by decide), hz (0,-1,5) (by decide), hz (-1,0,5) (by decide), hz (-1,-1,6) (by decide), hz (-1,-1,5) (by decide)] at e4
  have e5 := hc (1,0,6)
  change W (1,0,6) + (W (1,0,5) + (W (1,-1,6) + (W (1,-1,5) + (W (0,0,6) + (W (0,0,5) + (W (0,-1,6) + (W (0,-1,5) + 0))))))) = 1 at e5
  simp [hz (1,0,5) (by decide), hz (1,-1,6) (by decide), hz (1,-1,5) (by decide), hz (0,0,6) (by decide), hz (0,0,5) (by decide), hz (0,-1,5) (by decide)] at e5
  have e6 := hc (2,1,6)
  change W (2,1,6) + (W (2,1,5) + (W (2,0,6) + (W (2,0,5) + (W (1,1,6) + (W (1,1,5) + (W (1,0,6) + (W (1,0,5) + 0))))))) = 1 at e6
  simp [hz (2,1,6) (by decide), hz (2,0,6) (by decide), hz (2,0,5) (by decide), hz (1,1,6) (by decide), hz (1,1,5) (by decide), hz (1,0,5) (by decide)] at e6
  have e7 := hc (2,2,5)
  change W (2,2,5) + (W (2,2,4) + (W (2,1,5) + (W (2,1,4) + (W (1,2,5) + (W (1,2,4) + (W (1,1,5) + (W (1,1,4) + 0))))))) = 1 at e7
  simp [hz (2,2,5) (by decide), hz (2,2,4) (by decide), hz (2,1,4) (by decide), hz (1,2,5) (by decide), hz (1,1,5) (by decide), hz (1,1,4) (by decide)] at e7
  linarith

theorem forcedAt13 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (3,0,2) = 1/2 := by
  have e0 := hc (4,0,2)
  change W (4,0,2) + (W (4,0,1) + (W (4,-1,2) + (W (4,-1,1) + (W (3,0,2) + (W (3,0,1) + (W (3,-1,2) + (W (3,-1,1) + 0))))))) = 1 at e0
  simp [hz (4,0,2) (by decide), hz (4,0,1) (by decide), hz (4,-1,1) (by decide), hz (3,0,1) (by decide), hz (3,-1,2) (by decide), hz (3,-1,1) (by decide)] at e0
  have e1 := hc (4,-1,2)
  change W (4,-1,2) + (W (4,-1,1) + (W (4,-2,2) + (W (4,-2,1) + (W (3,-1,2) + (W (3,-1,1) + (W (3,-2,2) + (W (3,-2,1) + 0))))))) = 1 at e1
  simp [hz (4,-1,1) (by decide), hz (4,-2,2) (by decide), hz (3,-1,2) (by decide), hz (3,-1,1) (by decide), hz (3,-2,2) (by decide), hz (3,-2,1) (by decide)] at e1
  have e2 := hc (4,-2,2)
  change W (4,-2,2) + (W (4,-2,1) + (W (4,-3,2) + (W (4,-3,1) + (W (3,-2,2) + (W (3,-2,1) + (W (3,-3,2) + (W (3,-3,1) + 0))))))) = 1 at e2
  simp [hz (4,-2,2) (by decide), hz (4,-3,1) (by decide), hz (3,-2,2) (by decide), hz (3,-2,1) (by decide), hz (3,-3,2) (by decide), hz (3,-3,1) (by decide)] at e2
  have e3 := hc (4,-3,2)
  change W (4,-3,2) + (W (4,-3,1) + (W (4,-4,2) + (W (4,-4,1) + (W (3,-3,2) + (W (3,-3,1) + (W (3,-4,2) + (W (3,-4,1) + 0))))))) = 1 at e3
  simp [hz (4,-3,1) (by decide), hz (4,-4,2) (by decide), hz (4,-4,1) (by decide), hz (3,-3,2) (by decide), hz (3,-3,1) (by decide), hz (3,-4,1) (by decide)] at e3
  have e4 := hc (4,-4,2)
  change W (4,-4,2) + (W (4,-4,1) + (W (4,-5,2) + (W (4,-5,1) + (W (3,-4,2) + (W (3,-4,1) + (W (3,-5,2) + (W (3,-5,1) + 0))))))) = 1 at e4
  simp [hz (4,-4,2) (by decide), hz (4,-4,1) (by decide), hz (4,-5,1) (by decide), hz (3,-4,1) (by decide), hz (3,-5,2) (by decide), hz (3,-5,1) (by decide)] at e4
  have e5 := hc (5,-4,2)
  change W (5,-4,2) + (W (5,-4,1) + (W (5,-5,2) + (W (5,-5,1) + (W (4,-4,2) + (W (4,-4,1) + (W (4,-5,2) + (W (4,-5,1) + 0))))))) = 1 at e5
  simp [hz (5,-4,1) (by decide), hz (5,-5,2) (by decide), hz (5,-5,1) (by decide), hz (4,-4,2) (by decide), hz (4,-4,1) (by decide), hz (4,-5,1) (by decide)] at e5
  have e6 := hc (6,-3,2)
  change W (6,-3,2) + (W (6,-3,1) + (W (6,-4,2) + (W (6,-4,1) + (W (5,-3,2) + (W (5,-3,1) + (W (5,-4,2) + (W (5,-4,1) + 0))))))) = 1 at e6
  simp [hz (6,-3,2) (by decide), hz (6,-4,2) (by decide), hz (6,-4,1) (by decide), hz (5,-3,2) (by decide), hz (5,-3,1) (by decide), hz (5,-4,1) (by decide)] at e6
  have e7 := hc (6,-2,1)
  change W (6,-2,1) + (W (6,-2,0) + (W (6,-3,1) + (W (6,-3,0) + (W (5,-2,1) + (W (5,-2,0) + (W (5,-3,1) + (W (5,-3,0) + 0))))))) = 1 at e7
  simp [hz (6,-2,1) (by decide), hz (6,-2,0) (by decide), hz (6,-3,0) (by decide), hz (5,-2,1) (by decide), hz (5,-3,1) (by decide), hz (5,-3,0) (by decide)] at e7
  have e8 := hc (5,-2,1)
  change W (5,-2,1) + (W (5,-2,0) + (W (5,-3,1) + (W (5,-3,0) + (W (4,-2,1) + (W (4,-2,0) + (W (4,-3,1) + (W (4,-3,0) + 0))))))) = 1 at e8
  simp [hz (5,-2,1) (by decide), hz (5,-3,1) (by decide), hz (5,-3,0) (by decide), hz (4,-2,0) (by decide), hz (4,-3,1) (by decide), hz (4,-3,0) (by decide)] at e8
  linarith

theorem forcedAt14 (W : Point → ℝ) (hc : RealCover W) (hz : Supported W) :
    W (3,2,0) = 1/2 := by
  have e0 := hc (4,2,1)
  change W (4,2,1) + (W (4,2,0) + (W (4,1,1) + (W (4,1,0) + (W (3,2,1) + (W (3,2,0) + (W (3,1,1) + (W (3,1,0) + 0))))))) = 1 at e0
  simp [hz (4,2,0) (by decide), hz (4,1,1) (by decide), hz (4,1,0) (by decide), hz (3,2,1) (by decide), hz (3,1,1) (by decide), hz (3,1,0) (by decide)] at e0
  have e1 := hc (4,2,2)
  change W (4,2,2) + (W (4,2,1) + (W (4,1,2) + (W (4,1,1) + (W (3,2,2) + (W (3,2,1) + (W (3,1,2) + (W (3,1,1) + 0))))))) = 1 at e1
  simp [hz (4,2,2) (by decide), hz (4,1,1) (by decide), hz (3,2,2) (by decide), hz (3,2,1) (by decide), hz (3,1,2) (by decide), hz (3,1,1) (by decide)] at e1
  have e2 := hc (4,1,2)
  change W (4,1,2) + (W (4,1,1) + (W (4,0,2) + (W (4,0,1) + (W (3,1,2) + (W (3,1,1) + (W (3,0,2) + (W (3,0,1) + 0))))))) = 1 at e2
  simp [hz (4,1,1) (by decide), hz (4,0,2) (by decide), hz (4,0,1) (by decide), hz (3,1,2) (by decide), hz (3,1,1) (by decide), hz (3,0,1) (by decide)] at e2
  have e3 := hc (4,0,2)
  change W (4,0,2) + (W (4,0,1) + (W (4,-1,2) + (W (4,-1,1) + (W (3,0,2) + (W (3,0,1) + (W (3,-1,2) + (W (3,-1,1) + 0))))))) = 1 at e3
  simp [hz (4,0,2) (by decide), hz (4,0,1) (by decide), hz (4,-1,1) (by decide), hz (3,0,1) (by decide), hz (3,-1,2) (by decide), hz (3,-1,1) (by decide)] at e3
  have e4 := hc (5,0,2)
  change W (5,0,2) + (W (5,0,1) + (W (5,-1,2) + (W (5,-1,1) + (W (4,0,2) + (W (4,0,1) + (W (4,-1,2) + (W (4,-1,1) + 0))))))) = 1 at e4
  simp [hz (5,0,1) (by decide), hz (5,-1,2) (by decide), hz (5,-1,1) (by decide), hz (4,0,2) (by decide), hz (4,0,1) (by decide), hz (4,-1,1) (by decide)] at e4
  have e5 := hc (6,1,2)
  change W (6,1,2) + (W (6,1,1) + (W (6,0,2) + (W (6,0,1) + (W (5,1,2) + (W (5,1,1) + (W (5,0,2) + (W (5,0,1) + 0))))))) = 1 at e5
  simp [hz (6,1,2) (by decide), hz (6,0,2) (by decide), hz (6,0,1) (by decide), hz (5,1,2) (by decide), hz (5,1,1) (by decide), hz (5,0,1) (by decide)] at e5
  have e6 := hc (6,2,1)
  change W (6,2,1) + (W (6,2,0) + (W (6,1,1) + (W (6,1,0) + (W (5,2,1) + (W (5,2,0) + (W (5,1,1) + (W (5,1,0) + 0))))))) = 1 at e6
  simp [hz (6,2,1) (by decide), hz (6,2,0) (by decide), hz (6,1,0) (by decide), hz (5,2,1) (by decide), hz (5,1,1) (by decide), hz (5,1,0) (by decide)] at e6
  have e7 := hc (5,2,1)
  change W (5,2,1) + (W (5,2,0) + (W (5,1,1) + (W (5,1,0) + (W (4,2,1) + (W (4,2,0) + (W (4,1,1) + (W (4,1,0) + 0))))))) = 1 at e7
  simp [hz (5,2,1) (by decide), hz (5,1,1) (by decide), hz (5,1,0) (by decide), hz (4,2,0) (by decide), hz (4,1,1) (by decide), hz (4,1,0) (by decide)] at e7
  linarith

theorem canonicalForced (W : Point → ℝ) (hc : RealCover W) (hz : Supported W)
    {p : Point} (hp : p ∈ residues) : W p = forced p := by
  by_cases hw : twiceWeight p = 0
  · simpa [forced, hw] using hz p hw
  have hself : period p = p := by
    unfold residues at hp
    simp only [List.mem_flatMap,List.mem_map,List.mem_cons,List.not_mem_nil,
      or_false] at hp
    rcases hp with ⟨x,hx,y,hy,z,hz,pEq⟩
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
      rcases hz with rfl|rfl|rfl|rfl <;> subst p <;> decide
  by_cases hu : p = (0,0,0)
  · subst p
    change W (0,0,0) = 1
    exact forcedAt0 W hc hz
  have hm : p ∈ halfStarts := by
    by_cases hm : p ∈ halfStarts
    · exact hm
    · exact False.elim (hw (by simp [twiceWeight,hself,hu,hm]))
  simp only [halfStarts,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact forcedAt1 W hc hz
  · exact forcedAt2 W hc hz
  · exact forcedAt3 W hc hz
  · exact forcedAt4 W hc hz
  · exact forcedAt5 W hc hz
  · exact forcedAt6 W hc hz
  · exact forcedAt7 W hc hz
  · exact forcedAt8 W hc hz
  · exact forcedAt9 W hc hz
  · exact forcedAt10 W hc hz
  · exact forcedAt11 W hc hz
  · exact forcedAt12 W hc hz
  · exact forcedAt13 W hc hz
  · exact forcedAt14 W hc hz

theorem nonperiodicRealRigidity (W : Point → ℝ)
    (hc : RealCover W) (hz : Supported W) (p : Point) : W p = forced p := by
  let s := sub p (period p)
  have hs : period s = (0,0,0) := by
    rcases p with ⟨p1,p2,p3⟩
    simp [s,period,sub,Int.sub_emod_emod]
  have ht : add s (period p) = p := by
    rcases p with ⟨p1,p2,p3⟩
    simp [s,add,sub]
  have hper : period (period p) = period p := by
    rcases p with ⟨p1,p2,p3⟩
    simp [period]
  have hh := canonicalForced (fun q => W (add s q)) (translatedCover hc s)
    (translatedSupport hz hs) (period_mem p)
  simpa [ht,forced,twiceWeight,hper] using hh

#print axioms nonperiodicRealRigidity

theorem forcedEq (p : Point) : forced p = (twiceWeight p : ℝ)/2 := by
  by_cases h2 : twiceWeight p = 2
  · norm_num [forced,h2]
  by_cases h1 : twiceWeight p = 1
  · norm_num [forced,h1]
  have hz : twiceWeight p = 0 := by
    unfold twiceWeight at *
    split at h2 <;> simp_all
  norm_num [forced,hz]

theorem twiceSum (xs : List Point) :
    2 * (xs.map forced).sum = ((xs.map twiceWeight).sum : ℝ) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    rw [mul_add,ih,forcedEq]
    linarith

theorem forcedCover : RealCover forced := by
  intro c
  have he := twiceSum (starts c)
  have hw := everyHalfGridCell c
  unfold cover at hw
  rw [hw] at he
  norm_num at he
  linarith

def origin : Point := (0,0,0)

def restore (W : Point → ℝ) (p : Point) : ℝ := W p + if p = origin then 1 else 0

def gridExample (p : Point) : ℝ := if p = origin then 0 else forced p

def GridWeakComplement (W : Point → ℝ) : Prop :=
  (∀ p, 0 ≤ W p) ∧ RealCover (restore W)

theorem restoreExample : restore gridExample = forced := by
  funext p
  by_cases hp : p = origin
  · subst p
    have h0 : forced origin = 1 := rfl
    simp [restore,gridExample,h0]
  · simp [restore,gridExample,hp]

theorem gridExampleIsWeakComplement : GridWeakComplement gridExample := by
  constructor
  · intro p
    unfold gridExample forced
    split <;> try norm_num
    split <;> try norm_num
    split <;> norm_num
  · rw [restoreExample]
    exact forcedCover

theorem gridExampleIsFractional : gridExample (0,1,2) = 1/2 := by
  have h₁ : twiceWeight (0,1,2) = 1 := by decide
  have h₂ : (0,1,2) ≠ origin := by decide
  simp [gridExample,forced,h₁,h₂]

theorem gridExampleIsExtreme (W₁ W₂ : Point → ℝ) (t : ℝ) (h0 : 0 < t) (h1 : t < 1)
    (hW₁ : GridWeakComplement W₁) (hW₂ : GridWeakComplement W₂)
    (hdecomp : ∀ p, gridExample p = t*W₁ p + (1-t)*W₂ p) :
    W₁ = gridExample ∧ W₂ = gridExample := by
  have hs (p : Point) (hz : twiceWeight p = 0) :
      restore W₁ p = 0 ∧ restore W₂ p = 0 := by
    have hp : p ≠ origin := by
      intro he
      subst p
      exact (by decide : twiceWeight origin ≠ 0) hz
    have h := hdecomp p
    simp only [gridExample,forced,hp,hz] at h
    norm_num at h
    have hPos₁ := mul_nonneg h0.le (hW₁.1 p)
    have hOther : 0 < 1-t := by linarith
    have hPos₂ := mul_nonneg hOther.le (hW₂.1 p)
    have eq₁ : t*W₁ p = 0 := by linarith
    have eq₂ : (1-t)*W₂ p = 0 := by linarith
    simp only [restore,hp,if_false,add_zero]
    exact ⟨(mul_eq_zero.mp eq₁).resolve_left h0.ne',
      (mul_eq_zero.mp eq₂).resolve_left hOther.ne'⟩
  constructor
  · funext p
    have h := nonperiodicRealRigidity (restore W₁) hW₁.2 (fun q hq => (hs q hq).1) p
    rw [← restoreExample] at h
    unfold restore at h
    linarith
  · funext p
    have h := nonperiodicRealRigidity (restore W₂) hW₂.2 (fun q hq => (hs q hq).2) p
    rw [← restoreExample] at h
    unfold restore at h
    linarith

#print axioms gridExampleIsWeakComplement
#print axioms gridExampleIsFractional
#print axioms gridExampleIsExtreme

end
end UnitCube
