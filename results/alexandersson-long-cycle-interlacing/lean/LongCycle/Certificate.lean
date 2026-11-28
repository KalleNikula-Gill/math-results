import LongCycle.HintData
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range

namespace LongCycle.Finite

def every (n : Nat) (f : Nat → Bool) := (List.range n).all f
def slot {α : Type} [Inhabited α] (a : Array α) (i : Nat) := a[i]?.getD default

def half (n : Nat) := (n-2)/2
def term (m i : Nat) (p : Row) : Int :=
  (i:Int)*coeff p i + if i=0 then 0 else ((m:Int)+1-(i:Int))*coeff p (i-1)

def mulTerm (c p : Row) (i : Nat) : Int :=
  ∑ j ∈ Finset.range (i+1), coeff c j * coeff p (i-j)

structure Record where
  p : Row := #[]
  br : Brackets := #[]
deriving Inhabited

def draw (data : ByteArray) (n start : Nat) (old : Brackets) : Brackets := Id.run do
  let sites := ((if n%2=0 then #[(denominator,denominator)] else #[]) ++ old).push (0,0)
  let mut br := #[]
  for j in [1:sites.size] do
    let lo := (slot sites j).2
    let hi := (slot sites (j-1)).1
    br := br.push (subinterval (hintAt data (start+j-1)) lo hi)
  return br

def seedRecords (data : ByteArray) (N : Nat) : Array Record := Id.run do
  let mut rows : Array Record := #[{}, {}, {p := #[0,1]}]
  let mut pos := 0
  for n in [3:N+1] do
    let prev := slot rows (n-1)
    let br := draw data n pos prev.br
    rows := rows.push ⟨inserted (n-1) prev.p,br⟩
    pos := pos + half n
  return rows

def offset (N k : Nat) : Nat := Id.run do
  let mut pos := 0
  for n in [3:N+1] do pos := pos + half n
  for j in [3:k] do
    for n in [2*j:N+1] do pos := pos + half n
  return pos

def records (data : ByteArray) (seed : Array Record) (N k : Nat) : Array Record := Id.run do
  let mut rows : Array Record := Array.ofFn fun i : Fin (2*k) =>
    if i.val=0 then {p := #[1]} else if k ≤ i.val then slot seed i.val else {}
  let mut pos := offset N k
  for n in [2*k:N+1] do
    let old := slot rows (n-1)
    let p := overlap k (n-1) old.p (slot seed k).p (slot rows (n-k)).p
    let br := draw data n pos old.br
    rows := rows.push ⟨p,br⟩
    pos := pos + half n
  return rows

def seedsValid (N : Nat) (s : Array Record) : Bool :=
  every (N+1) fun n =>
    if n<2 then true else if n=2 then (slot s n).p == #[0,1] else
    let p := (slot s n).p
    p.size == n && every n fun i => coeff p i == term (n-1) i (slot s (n-1)).p

def rowLaw (k n : Nat) (s rows : Array Record) : Bool :=
  let p := (slot rows n).p
  if n=0 then p == #[1] else if n<k then p == #[] else if n<2*k then p == (slot s n).p else
  let prev := (slot rows (n-1)).p
  let c := (slot s k).p
  let lag := (slot rows (n-k)).p
  let b : Int := choose (n-1) (k-1)
  p.size == n && every n fun i => coeff p i == term (n-1) i prev + b*mulTerm c lag i

def clipped (br : Brackets) (i : Nat) : Bracket :=
  let z := slot br i
  (max 1 z.1, min (denominator-1) z.2)

/-- Endpoints are the absolute numerator and positive denominator of -t. -/
abbrev Point := Nat × Nat
abbrev Box := Point × Point

def fullBox (n : Nat) (br : Brackets) (i : Nat) : Box :=
  if i < half n then
    let z := clipped br (half n-1-i)
    ((denominator,z.1),(denominator,z.2))
  else if n-2-half n ≤ i then
    let z := clipped br (i-(n-2-half n))
    ((z.2,denominator),(z.1,denominator))
  else ((denominator,denominator-1),(denominator-1,denominator))

def precedes (b c : Box) : Bool := decide (c.1.1*b.2.2 ≤ b.2.1*c.1.2)

def rowGeometry (n : Nat) (r : Record) : Bool :=
  let q := r.p.toList.tail
  let sc := q.reverse.map (·*scale)
  every (half n) (fun i =>
    let z := clipped r.br i
    (z.1 < z.2) && (checkedSign sc q.length z.1 * checkedSign sc q.length z.2 < 0)) &&
  every (n-3) (fun i => precedes (fullBox n r.br i) (fullBox n r.br (i+1)))

def pairGeometry (n : Nat) (rows : Array Record) : Bool :=
  let a := (slot rows n).br
  let b := (slot rows (n+1)).br
  every (n-2) fun i =>
    precedes (fullBox (n+1) b i) (fullBox n a i) &&
    precedes (fullBox n a i) (fullBox (n+1) b (i+1))

def rowsValid (N k : Nat) (s rows : Array Record) : Bool :=
  every (N+1) fun n =>
    rowLaw k n s rows &&
    (if 2*k-1 ≤ n then rowGeometry n (slot rows n) else true) &&
    (if 2*k-1 ≤ n && n<N then pairGeometry n rows else true)

def certificate (data : ByteArray) (N : Nat) : Bool :=
  let s := seedRecords data N
  seedsValid N s && every (N/2+1) fun k =>
    if k<3 then true else rowsValid N k s (records data s N k)

end LongCycle.Finite
