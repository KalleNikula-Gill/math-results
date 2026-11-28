import Mathlib.Data.Nat.Choose.Basic

namespace LongCycle.Finite

abbrev Row := Array Int
abbrev Bracket := Nat × Nat
abbrev Brackets := Array Bracket

def denominator : Nat := 2^270
def scale : Int := 2^45

def coeff (p : Row) (i : Nat) : Int := p[i]?.getD 0

/-- Unrestricted insertion into any existing edge, row in ascending degree. -/
def inserted (m : Nat) (p : Row) : Row :=
  Array.ofFn fun i : Fin (m+1) =>
    (i.val : Int) * coeff p i.val +
    if i.val = 0 then 0 else ((m : Int) + 1 - (i.val : Int)) * coeff p (i.val-1)

/-- The convolution coefficient of two ordinary generating polynomials. -/
def convolution (c p : Row) (i : Nat) : Int := Id.run do
  let mut total := 0
  for j in [0:min c.size (i+1)] do
    total := total + coeff c j * coeff p (i-j)
  return total

def choose (n k : Nat) : Nat := if k ≤ n then n.factorial / (k.factorial*(n-k).factorial) else 0

theorem choose_correct (n k : Nat) : choose n k = n.choose k := by
  by_cases h : k ≤ n
  · simp [choose,h,Nat.choose_eq_factorial_div_factorial h]
  · simp [choose,h,Nat.choose_eq_zero_of_lt (by omega : n < k)]

def overlap (k m : Nat) (prev cycle lag : Row) : Row :=
  let p := inserted m prev
  let b : Int := choose m (k-1)
  Array.ofFn fun i : Fin (m+1) => coeff p i.val + b * convolution cycle lag i.val

/-- For a scaled coefficient list in descending degree order. -/
def approx (p : List Int) (a : Nat) : Int :=
  p.foldl (fun w c => c - (((a : Int)*w) >>> 270)) 0

def exact (p : List Int) (a : Nat) : Int :=
  (p.foldl (fun (wd : Int × Int) c =>
    (c*wd.2 - (a : Int)*wd.1, wd.2*(denominator : Int))) (0,1)).1

/-- Only the strict sign is used. Ambiguous estimates use a cleared denominator. -/
def checkedSign (p : List Int) (len a : Nat) : Int :=
  let v := approx p a
  if (len : Int) < v then 1 else if v < -(len : Int) then -1 else (exact p a).sign

def subinterval (hint : Nat) (lo hi : Nat) : Bracket := Id.run do
  let mut l := lo
  let mut u := hi
  for i in [0:8] do
    let m := (l+u)/2
    if l < m && m < u then
      if hint.testBit (7-i) then l := m else u := m
  return (l,u)

def digit (c : UInt8) : Nat :=
  let n := c.toNat
  if n ≤ 57 then n-48 else n-87

def hintAt (data : ByteArray) (i : Nat) : Nat :=
  16*digit (data[2*i]?.getD 48) + digit (data[2*i+1]?.getD 48)

/-- Check the degree and symmetry, then require a strict sign change in each
subinterval. Bounds are recorded in increasing coordinate order inside each
pair. The array of intervals is ordered from one down to zero. -/
def stage (data : ByteArray) (start n : Nat) (p : Row) (old : Brackets) :
    Option Brackets := do
  let q := p.extract 1 p.size
  guard (p.size == n && coeff p 0 == 0 && coeff q 0 == 1 && q.back? == some 1)
  guard (q == q.reverse)
  let scaled := q.reverse.toList.map (· * scale)
  let sites := ((if n % 2 = 0 then #[(denominator,denominator)] else #[]) ++ old).push (0,0)
  let mut result := #[]
  for j in [1:sites.size] do
    let lo := (sites[j]?.getD (0,0)).2
    let hi := (sites[j-1]?.getD (0,0)).1
    let b := subinterval (hintAt data (start+j-1)) lo hi
    guard (lo ≤ b.1 && b.1 < b.2 && b.2 ≤ hi && hi ≤ denominator)
    guard (checkedSign scaled q.size b.1 * checkedSign scaled q.size b.2 < 0)
    result := result.push b
  guard (result.size == (n-2)/2)
  return result

def cycleSeeds (data : ByteArray) (N : Nat) : Option (Array Row × Array Brackets × Nat) := do
  let mut cs := #[#[],#[],#[0,1]]
  let mut bs : Array Brackets := #[#[],#[],#[]]
  let mut pos := 0
  for n in [3:N+1] do
    let c := inserted (n-1) (cs.back?.getD #[])
    let br ← stage data pos n c (bs.back?.getD #[])
    pos := pos + br.size
    cs := cs.push c
    bs := bs.push br
  return (cs,bs,pos)

def restricted (data : ByteArray) (cs : Array Row) (bs : Array Brackets)
    (N k start : Nat) : Option Nat := do
  let mut rows : Array Row := Array.ofFn fun i : Fin (2*k) =>
    if i.val = 0 then #[1] else if k ≤ i.val then cs[i.val]?.getD #[] else #[]
  let mut br := bs[2*k-1]?.getD #[]
  let mut pos := start
  for n in [2*k:N+1] do
    let p := overlap k (n-1) (rows.back?.getD #[]) (cs[k]?.getD #[]) (rows[n-k]?.getD #[])
    br ← stage data pos n p br
    rows := rows.push p
    pos := pos + br.size
  return pos

def checkAll (data : ByteArray) (N : Nat) : Option (Nat × Nat) := do
  let (cs,bs,seedCount) ← cycleSeeds data N
  let mut pos := seedCount
  for k in [3:N/2+1] do
    pos ← restricted data cs bs N k pos
  guard (data.size == 2*pos+1)
  return (seedCount,pos-seedCount)

end LongCycle.Finite
