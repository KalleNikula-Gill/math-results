import Std

namespace MinimumCycle

/-- Increasing-order integer coefficients. Absent entries are zero. -/
abbrev Coeffs := List Int

def coefficient (p : Coeffs) (i : Nat) : Int := p[i]?.getD 0

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => choose n j + choose n (j + 1)

/-- The coefficient at t^i of m t P + t (1 - t) P'. -/
def insertionCoeff (m : Nat) (p : Coeffs) (i : Nat) : Int :=
  (i : Int) * coefficient p i +
    if i = 0 then 0 else ((m : Int) - ((i - 1 : Nat) : Int)) * coefficient p (i - 1)

/-- The coefficient at t^i of A B. -/
def convolutionCoeff (a b : Coeffs) (i : Nat) : Int :=
  ((List.range (i + 1)).map (fun j => coefficient a j * coefficient b (i - j))).sum

/-- Single-cycle coefficient rows C_0,...,C_N.
    We only use C_j for j >= 2. -/
def cycleRows (N : Nat) : List Coeffs :=
  (List.range (N - 2)).foldl (fun rows i =>
    let m := i + 2
    rows ++ [(List.range (m + 1)).map (insertionCoeff m (rows[m]?.getD []))])
    [[], [], [0, 1]]

/-- Recurrence-generated coefficient rows E(0,k),...,E(N,k).
    Row n >= k has length n; its first element is the zero constant term. -/
def permittedRows (k N : Nat) : List Coeffs :=
  let ck := (cycleRows k)[k]?.getD []
  (List.range N).foldl (fun rows m =>
    let n := m + 1
    let newRow := if n < k then [] else (List.range n).map fun i =>
      insertionCoeff m (rows[m]?.getD []) i +
      (choose m (k - 1) : Int) * convolutionCoeff ck (rows[n - k]?.getD []) i
    rows ++ [newRow]) [[1]]

def normalized (k n : Nat) : Coeffs :=
  ((permittedRows k n)[n]?.getD []).drop 1

def den : Nat := 65536 * 65536

/-- Exactly den^degree * P(-x/den) for a nonempty coefficient row. -/
def dyadicNumerator (p : Coeffs) (x : Nat) : Int :=
  ((p.reverse.foldl (fun (w, d) c => (c*d - (x : Int)*w, d*(den : Int))) (0, 1))).1

/-- An endpoint may be an exact zero if the bracket is a singleton;
    otherwise the signs at the two distinct endpoints must be opposite. -/
def rootBracket (p : Coeffs) (lo hi : Nat) : Prop :=
  0 < lo ∧ hi < den ∧
    ((lo < hi ∧ dyadicNumerator p lo * dyadicNumerator p hi < 0) ∨
     (lo = hi ∧ dyadicNumerator p lo = 0))

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

/-- First nonsingle-cycle row for minimum cycle length three. -/
theorem first_overlap_coefficient_rows :
    normalized 3 6 = [1, 36, 86, 36, 1] ∧
    normalized 3 7 = [1, 92, 477, 477, 92, 1] := by decide

/-- Four exact, mutually separated dyadic sign brackets for the
    k=3 pair n=6,7, alternating in the coordinate x=-t on (0,1). -/
theorem first_overlap_brackets :
    rootBracket (normalized 3 7) (704 * 65536) (768 * 65536) ∧
    rootBracket (normalized 3 6) (1920 * 65536) (1984 * 65536) ∧
    rootBracket (normalized 3 7) (15552 * 65536) (15616 * 65536) ∧
    rootBracket (normalized 3 6) (32576 * 65536) (32640 * 65536) ∧
    ((768 * 65536) : Nat) < (1920 * 65536) ∧ ((1984 * 65536) : Nat) < (15552 * 65536) ∧ ((15616 * 65536) : Nat) < (32576 * 65536) := by
  unfold rootBracket
  decide

abbrev Bracket := Nat × Nat

/-- Exact bisection, using only integer Horner numerators. -/
def bisect (p : Coeffs) : Nat → Bracket → Bracket
  | 0, b => b
  | fuel + 1, (lo, hi) =>
    let mid := (lo + hi) / 2
    if lo < mid ∧ mid < hi then
      let w := dyadicNumerator p mid
      if w = 0 then (mid, mid)
      else if dyadicNumerator p lo * w > 0 then bisect p fuel (mid, hi)
      else bisect p fuel (lo, mid)
    else (lo, hi)

def gapsFrom : Bracket → List Bracket → List Bracket
  | _, [] => []
  | prev, curr :: rest => (prev.2, curr.1) :: gapsFrom curr rest

def gaps (n : Nat) (old : List Bracket) : List Bracket :=
  gapsFrom (0, 0) (if n % 2 = 0 then old ++ [(den, den)] else old)

/-- Bisection witness must belong to the given gap and certify a root there.
    The initial gap endpoints must strictly straddle the root; strict signs
    and maximal-root count are checked separately from bisection. -/
def gapWitness (p : Coeffs) (gap b : Bracket) : Bool :=
  decide (gap.1 ≤ b.1 ∧ b.2 ≤ gap.2 ∧
    dyadicNumerator p gap.1 * dyadicNumerator p gap.2 < 0) &&
  ((decide (0 < b.1 ∧ b.2 < den)) &&
    decide ((b.1 < b.2 ∧ dyadicNumerator p b.1 * dyadicNumerator p b.2 < 0) ∨
            (b.1 = b.2 ∧ dyadicNumerator p b.1 = 0)))

def documentedStage (n : Nat) (p : Coeffs) (old : List Bracket) : List Bracket × Bool :=
  let g := gaps n old
  let bs := g.map (bisect p 8)
  (bs, (decide (p.length = n - 1 ∧ p.head? = some 1 ∧ p.getLast? = some 1 ∧
               p = p.reverse ∧ bs.length = (n - 2) / 2)) &&
       (g.zip bs).all (fun (G, B) => gapWitness p G B))

def rowCertificate (k N : Nat) : Bool :=
  let rows := permittedRows k N
  let cs := cycleRows N
  ((List.range (N - 2)).foldl (fun (old, passed) i =>
    let n := i + 3
    let p := (if n < k then cs[n]?.getD [] else rows[n]?.getD []).drop 1
    let (bs, ok) := documentedStage n p old
    (bs, passed && ok)) ([], true)).2

def finiteCertificate (N : Nat) : Bool :=
  (List.range (N / 2 - 2)).all fun i => rowCertificate (i + 3) N

/-- Kernel checks every local step for 3 <= k <= 8 and 3 <= n <= 16,
    using the single-cycle rows as seeds before n = k.
    These cover every nonsingle-cycle row of size at most 16.
    This assertion does not use rational or real root extraction. -/
theorem finite_arithmetic_through_16 : finiteCertificate 16 = true := by decide

private def scaledStep (x : Nat) (wd : Int × Int) (c : Int) : Int × Int :=
  (c*wd.2 - (x : Int)*wd.1, wd.2*(den : Int))

private theorem fold_scale (p : Coeffs) (x : Nat) (w d : Int) :
    (p.foldl (scaledStep x) (w, d)).2 = d * (den : Int)^p.length := by
  induction p generalizing w d with
  | nil => simp
  | cons c p ih =>
    simp only [List.foldl_cons, scaledStep, List.length_cons]
    rw [ih, Int.pow_succ]
    ac_rfl

/-- The sign evaluator is the exact cleared-denominator Horner recurrence.
    This theorem is symbolic, not a finite evaluation. -/
theorem dyadicNumerator_cons (c : Int) (p : Coeffs) (x : Nat) :
    dyadicNumerator (c :: p) x =
      c * (den : Int)^p.length - (x : Int) * dyadicNumerator p x := by
  change ((c :: p).reverse.foldl (scaledStep x) (0, 1)).1 =
    c * (den : Int)^p.length - (x : Int) * (p.reverse.foldl (scaledStep x) (0, 1)).1
  simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, scaledStep]
  have h := fold_scale p.reverse x 0 1
  rw [List.length_reverse, Int.one_mul] at h
  rw [h]


theorem gapWitness_sound {p : Coeffs} {g b : Bracket} (h : gapWitness p g b = true) :
    rootBracket p b.1 b.2 ∧ g.1 ≤ b.1 ∧ b.2 ≤ g.2 ∧
    dyadicNumerator p g.1 * dyadicNumerator p g.2 < 0 := by
  simp only [gapWitness, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨⟨h.2.1.1, h.2.1.2, h.2.2⟩, h.1⟩

end MinimumCycle

#print axioms MinimumCycle.first_overlap_coefficient_rows
#print axioms MinimumCycle.first_overlap_brackets

#print axioms MinimumCycle.finite_arithmetic_through_16

#print axioms MinimumCycle.dyadicNumerator_cons
#print axioms MinimumCycle.gapWitness_sound

