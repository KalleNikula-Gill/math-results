import BoundaryGame

namespace CrimStack
open BoundaryGame Letter Q

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def walk (q : Q) : Word → Q
| [] => q
| b::w => walk (go q b) w

theorem walk_append (q : Q) (u v : Word) :
    walk q (u ++ v) = walk (walk q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons x u ih => exact ih (go q x)

theorem eval_walk (q : Q) (w : Word) : eval q w = acc (walk q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons x w ih => exact ih (go q x)

def rep (l : Letter) : Nat → Word
| 0 => []
| n+1 => l :: rep l n

@[simp] theorem rep_len (l : Letter) (n : Nat) : (rep l n).length = n := by
  induction n <;> simp [rep, *]

private theorem periodH (q : Q) (n : Nat) :
    walk q (rep H (n+4)) = walk q (rep H (n+2)) := by
  induction n generalizing q with
  | zero => cases q <;> rfl
  | succ n ih => exact ih (go q H)

private theorem periodV (n : Nat) :
    walk q1 (rep V (n+3)) = walk q1 (rep V (n+1)) := by
  rfl

abbrev Four := Q × Q × Q × Q
def step (p : Four) (l : Letter) : Four :=
  (go p.1 l, go p.2.1 l, go p.2.2.1 l, go p.2.2.2 l)

/-- The four runs read the middle of the same position, beginning immediately
after its first H. The first entry is the original game, the others the three
possible initial automaton states after adding the bottom block. -/
def contexts (u : Word) : Four :=
  (walk q1 u, walk q2 u, walk q6 u, walk q8 u)

private def state (i : Fin 29) : Four :=
  #[ (q1,q2,q6,q8), (q2,q4,q9,q5), (q3,q5,q10,q5), (q4,q2,q11,q8),
     (q5,q8,q12,q2), (q6,q8,q1,q8), (q7,q2,q13,q2), (q8,q5,q14,q5),
     (q8,q5,q15,q4), (q2,q5,q9,q5), (q9,q5,q2,q5), (q10,q5,q3,q5),
     (q8,q4,q15,q4), (q5,q8,q16,q8), (q5,q2,q12,q2), (q5,q2,q12,q8),
     (q4,q8,q11,q8), (q11,q8,q4,q8), (q12,q2,q5,q2), (q1,q8,q6,q8),
     (q13,q2,q7,q2), (q5,q8,q12,q8), (q8,q4,q15,q5), (q14,q5,q8,q5),
     (q15,q4,q8,q4), (q8,q5,q15,q5), (q16,q8,q5,q8), (q12,q8,q5,q8),
     (q15,q5,q8,q5) ][i.val]!

private theorem transitions :
    ∀ (i : Fin 29) (b : Bool), ∃ j : Fin 29, state j = step (state i) (letOf b) := by
  decide +kernel

private def walkFour (p : Four) (u : Word) : Four :=
  (walk p.1 u, walk p.2.1 u, walk p.2.2.1 u, walk p.2.2.2 u)

private theorem witnessAux (u : Word) (i : Fin 29) :
    ∃ j : Fin 29, state j = walkFour (state i) u := by
  induction u generalizing i with
  | nil =>
    refine ⟨i, ?_⟩
    cases state i
    rfl
  | cons x u ih =>
    have he : ∃ j : Fin 29, state j = step (state i) x := by
      cases x
      · exact transitions i false
      · exact transitions i true
    obtain ⟨j,hj⟩ := he
    exact (show ∃ k : Fin 29, state k = walkFour (step (state i) x) u from hj ▸ ih j)

private theorem witness (u : Word) : ∃ i : Fin 29, state i = contexts u :=
  witnessAux u 0

private def suffix (q : Q) (a : Nat) : Bool :=
  acc (go (walk (go q V) (rep H a)) V)

private theorem certified_cases : ∀ (i : Fin 29) (a : Fin 4) (b : Fin 3),
    a.val % 2 = b.val % 2 → acc (go (state i).1 V) = true →
    suffix (if b.val = 0 then (state i).2.1 else if b.val = 1 then (state i).2.2.1
      else (state i).2.2.2) a.val = true := by
  decide +kernel

def wrap (w : Word) (a b : Nat) : Word :=
  [H] ++ rep V b ++ w ++ rep H a ++ [V]

private def wrapValue (w : Word) (a b : Nat) : Bool :=
  acc (go (walk (walk (walk q1 (rep V b)) w) (rep H a)) V)

private theorem wrap_value (w : Word) (a b : Nat) :
    target (wrap w a b) = wrapValue w a b := by
  simp [wrap, wrapValue,target,eval_walk,walk_append,walk,go]

private theorem wrap_base (u : Word) (a b : Nat)
    (ha : a < 4) (hb : b < 3) (hpar : a % 2 = b % 2)
    (hw : target (H :: (u ++ [V])) = true) :
    wrapValue (H :: (u ++ [V])) a b = true := by
  obtain ⟨i, hi⟩ := witness u
  have ht : acc (go (state i).1 V) = true := by
    rw [hi]
    simpa [target,eval_walk,contexts,walk,walk_append,go] using hw
  have hc := certified_cases i ⟨a,ha⟩ ⟨b,hb⟩ hpar ht
  rw [hi] at hc
  have hbs : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases hbs with rfl|rfl|rfl <;>
    simpa [suffix,contexts,wrapValue,rep,walk,walk_append,go] using hc

private theorem wrapValue_even (u : Word) (a b : Nat) (hp : a % 2 = b % 2)
    (hw : target (H :: (u ++ [V])) = true) :
    wrapValue (H :: (u ++ [V])) a b = true := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ia =>
    by_cases ha : a < 4
    · induction b using Nat.strongRecOn with
      | ind b ib =>
        by_cases hb : b < 3
        · exact wrap_base u a b ha hb hp hw
        · have he : a % 2 = (b-2) % 2 := by omega
          have hm := ib (b-2) (by omega) he
          have hre := periodV (b-3)
          rw [show b-3+3 = b by omega, show b-3+1 = b-2 by omega] at hre
          simpa only [wrapValue,hre] using hm
    · have he : (a-2) % 2 = b % 2 := by omega
      have hm := ia (a-2) (by omega) b he
      have hre := periodH (walk (walk q1 (rep V b)) (H :: (u ++ [V]))) (a-4)
      rw [show a-4+4 = a by omega, show a-4+2 = a-2 by omega] at hre
      simpa only [wrapValue,hre] using hm

/-- Wrapping a nonempty normalized losing boundary preserves normal-play loss
whenever the two new run lengths have the same parity, including zero lengths. -/
theorem wrap_losing (u : Word) (a b : Nat) (hp : a % 2 = b % 2)
    (hw : Losing (H :: (u ++ [V]))) : Losing (wrap (H :: (u ++ [V])) a b) := by
  apply (exact_outcome _).mpr
  rw [wrap_value]
  exact wrapValue_even u a b hp ((exact_outcome _).mp hw)

private theorem trimR_snocV (w : Word) : trimR (w ++ [V]) = w ++ [V] := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    change trimR (x :: (w ++ [V])) = x :: (w ++ [V])
    cases x
    · simp only [trimR, ih]
      cases w <;> rfl
    · change V :: trimR (w ++ [V]) = V :: (w ++ [V])
      rw [ih]

theorem norm_HV (u : Word) : norm (H :: (u ++ [V])) = H :: (u ++ [V]) := by
  change trimL (trimR ((H :: u) ++ [V])) = H :: (u ++ [V])
  rw [trimR_snocV]
  rfl

/-- Hook with `br` rows below the top and `bc` columns beyond the first. -/
def hook (br bc : Nat) : Word := [H] ++ rep V br ++ rep H bc ++ [V]

/-- Stack a fitting boundary inside the hook. The empty stack is the hook. -/
def stack (w : Word) (br bc : Nat) : Word :=
  if w = [] then hook br bc else wrap w (bc - w.count H) (br - w.count V)

private theorem hook_parity (br bc : Nat) (hh : Losing (hook br bc)) :
    br % 2 = bc % 2 := by
  have ev := even_length_of_losing hh
  have eq : norm (hook br bc) = hook br bc := by
    simpa only [hook, List.singleton_append, List.cons_append, List.nil_append] using
      norm_HV (rep V br ++ rep H bc)
  rw [eq] at ev
  simp [hook] at ev
  omega

/-- CRIM Conjecture 8 in boundary-word coordinates. The hook dimensions are
`br+1` and `bc+1`. The inequalities are precisely the fit constraints. -/
theorem stack_losing (w : Word) (br bc : Nat)
    (hwf : w = [] ∨ ∃ u, w = H :: (u ++ [V]))
    (hfR : w.count V ≤ br) (hfC : w.count H ≤ bc)
    (hw : Losing w) (hh : Losing (hook br bc)) :
    Losing (stack w br bc) := by
  rcases hwf with rfl | ⟨u,rfl⟩
  · simpa only [stack, if_pos rfl] using hh
  · have he := even_length_of_losing hw
    rw [norm_HV] at he
    have hc := count_total (H :: (u ++ [V]))
    have hhpar := hook_parity br bc hh
    have hepar :
        (bc - (H :: (u ++ [V])).count H) % 2 =
          (br - (H :: (u ++ [V])).count V) % 2 := by omega
    simp only [stack, List.cons_ne_nil, if_false]
    exact wrap_losing _ _ _ hepar hw

/-- Read the row lengths from bottom to top, starting at horizontal offset `k`. -/
def rowsFrom (k : Nat) : Word → List Nat
  | [] => []
  | H :: w => rowsFrom (k + 1) w
  | V :: w => k :: rowsFrom k w

private theorem rows_append (k : Nat) (u v : Word) :
    rowsFrom k (u ++ v) = rowsFrom k u ++ rowsFrom (k + u.count H) v := by
  induction u generalizing k with
  | nil => simp [rowsFrom]
  | cons x u ih =>
    cases x
    · simp only [List.cons_append, rowsFrom, ih]
      have he : k + 1 + u.count H = k + (H :: u).count H := by
        simp only [List.count_cons_self]
        omega
      rw [he]
    · simpa [rowsFrom] using congrArg (List.cons k) (ih k)

private theorem rows_shift (k : Nat) (w : Word) :
    rowsFrom (k + 1) w = (rowsFrom k w).map (· + 1) := by
  induction w generalizing k with
  | nil => rfl
  | cons l w ih => cases l <;> simp [rowsFrom, ih]

private theorem rows_repV (k b : Nat) :
    rowsFrom k (rep V b) = List.replicate b k := by
  induction b <;> simp [rep, rowsFrom, List.replicate_succ, *]

private theorem rows_repH (k a : Nat) : rowsFrom k (rep H a) = [] := by
  induction a generalizing k <;> simp [rep, rowsFrom, *]

private theorem countH_repH (a : Nat) : (rep H a).count H = a := by
  induction a <;> simp [rep, *]

private theorem countH_repV (b : Nat) : (rep V b).count H = 0 := by
  induction b <;> simp [rep, *]

private theorem wrap_rows (w : Word) (a b : Nat) :
    rowsFrom 0 (wrap w a b) =
      List.replicate b 1 ++ (rowsFrom 0 w).map (· + 1) ++ [1 + w.count H + a] := by
  simp only [wrap, List.append_assoc, List.cons_append, List.nil_append, rowsFrom]
  simp only [rows_append, rows_repV, countH_repV, Nat.add_zero, rows_repH, countH_repH,
    List.nil_append, rowsFrom]
  rw [show (1 : Nat) = 0 + 1 from rfl, rows_shift]

/-- The definition uses the usual stack: fill the hook with extra rows of width
one, shift all rows of the inner partition by one, and retain the hook's top row. -/
theorem stack_rows (w : Word) (br bc : Nat) (hne : w ≠ []) (hfC : w.count H ≤ bc) :
    rowsFrom 0 (stack w br bc) =
      List.replicate (br - w.count V) 1 ++ (rowsFrom 0 w).map (· + 1) ++ [bc + 1] := by
  rw [stack, if_neg hne, wrap_rows]
  rw [show 1 + w.count H + (bc - w.count H) = bc + 1 by omega]

#print axioms wrap_losing
#print axioms stack_losing
#print axioms stack_rows

end CrimStack
