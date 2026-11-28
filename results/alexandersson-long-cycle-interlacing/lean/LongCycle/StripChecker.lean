import LongCycle.StripSupport

namespace LongCycle.Finite.ExtendedStrip

def data : ByteArray := (include_str "strip-grid.hex").toUTF8

def hexNat (bytes : ByteArray) (offset width : Nat) : Nat := Id.run do
  let mut z := 0
  for i in [offset:offset+width] do
    z := 16*z + digit (bytes[i]?.getD 48)
  return z

/-- Eleven hexadecimal digits encode a 32-bit positive numerator and a binary
denominator exponent. All strict endpoint tests use the decoded integer. -/
def site (bytes : ByteArray) (j : Nat) : Nat :=
  let a := hexNat bytes (11*j) 8
  let e := hexNat bytes (11*j+8) 3
  a <<< (320-e)

def readBrackets (bytes : ByteArray) (pos n : Nat) : Brackets :=
  Array.ofFn fun i : Fin (half n) =>
    (site bytes (2*(pos+i.val)),site bytes (2*(pos+i.val)+1))

def lowerSize (k : Nat) := max 256 (2*k-1)

def sectionStart (k : Nat) : Nat := Id.run do
  let mut pos := 0
  for j in [3:k] do
    for n in [lowerSize j:289] do pos := pos + half n
  return pos

def seeds : Array Record := Id.run do
  let mut rs : Array Record := #[{}, {}, {p := #[0,1]}]
  for n in [3:289] do
    rs := rs.push {p := inserted (n-1) (slot rs (n-1)).p}
  return rs

def stripRows (k : Nat) : Array Record := Id.run do
  let mut rs : Array Record := #[]
  let mut pos := sectionStart k
  for m in [0:289] do
    let p :=
      if m=0 then #[1] else if m<k then #[] else if m<2*k then (slot seeds m).p
      else overlap k (m-1) (slot rs (m-1)).p (slot seeds k).p (slot rs (m-k)).p
    let b := if lowerSize k ≤ m then readBrackets data pos m else #[]
    rs := rs.push ⟨p,b⟩
    pos := pos + b.size
  return rs

def stripValid (k : Nat) : Bool :=
  let rs := stripRows k
  every 289 fun n =>
    rowLaw k n seeds rs &&
    (if lowerSize k ≤ n then rowGeometryWide n (slot rs n) else true) &&
    (if lowerSize k ≤ n && n<288 then pairGeometryWide n rs else true)

theorem seeds_agree : seedsValid 288 seeds = true := by native_decide

theorem pair_of_stripValid {k n : Nat} (h : stripValid k = true)
    (hk : 3 ≤ k) (hn : 2*k-1 ≤ n) (hl : 256 ≤ n) (hu : n ≤ 287) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  let rs := stripRows k
  have hall (m : Nat) (hm : m ≤ 288) := every_spec.mp h m (by omega : m < 289)
  have law (m : Nat) (hm : m ≤ 288) : rowLaw k m seeds rs = true := by
    have hh := hall m hm
    simp only [Bool.and_eq_true] at hh
    exact hh.1.1
  have en (m : Nat) (hm : lowerSize k ≤ m) (hi : m ≤ 288) :
      rowGeometryWide m (slot rs m) = true := by
    have hh := hall m hi
    simp only [Bool.and_eq_true,if_pos hm] at hh
    exact hh.1.2
  have hlow : lowerSize k ≤ n := max_le hl hn
  have pair := hall n (by omega)
  simp only [Bool.and_eq_true,decide_eq_true hlow,decide_eq_true (by omega : n < 288),
    Bool.true_and,if_true] at pair
  exact pair_from_records hk (by omega) (model_of_laws seeds_agree hk law n (by omega))
    (model_of_laws seeds_agree hk law (n+1) (by omega))
    (en n hlow (by omega)) (en (n+1) (by omega) (by omega)) pair.2

end LongCycle.Finite.ExtendedStrip

