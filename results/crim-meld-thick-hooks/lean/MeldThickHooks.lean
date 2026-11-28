import BoundaryGame

/-! CRIM Conjecture 7 in boundary-word coordinates, using the actual game
from BoundaryGame. No assumption about the manuscript's peel criterion is needed. -/
namespace CrimMeld
open BoundaryGame
open Letter Q

/-- An H-H prefix and a V-V suffix are enough; the interior is unrestricted. -/
def DoubleEnds (w : Word) : Prop := ∃ m : Word, w = H :: H :: (m ++ [V,V])

private theorem eval_fold (a b : Word) (q : Q) :
    eval q (a ++ b) = eval (a.foldl go q) b := by
  induction a generalizing q with
  | nil => rfl
  | cons x a ih => exact ih (go q x)

private def phase (n : Nat) (q : Q) : Prop :=
  if n % 2 = 0 then q = q2 ∨ q = q8 else q = q4 ∨ q = q5

private theorem phase_step {n : Nat} {q : Q} (h : phase n q) (a : Letter) :
    phase (n + 1) (go q a) := by
  by_cases he : n % 2 = 0
  · have ho : (n + 1) % 2 ≠ 0 := by omega
    simp only [phase, he, if_true] at h
    rcases h with rfl | rfl <;> cases a <;> simp [phase, ho, go]
  · have ho : (n + 1) % 2 = 0 := by omega
    simp only [phase, he, if_false] at h
    rcases h with rfl | rfl <;> cases a <;> simp [phase, ho, go]

private theorem phase_fold {n : Nat} {q : Q} (h : phase n q) (m : Word) :
    phase (n + m.length) (m.foldl go q) := by
  induction m generalizing n q with
  | nil => simpa using h
  | cons x m ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (phase_step h x)

private theorem vv_outcome {n : Nat} {q : Q} (h : phase n q) :
    eval q [V,V] = true ↔ n % 2 = 0 := by
  by_cases he : n % 2 = 0
  · simp only [phase, he, if_true] at h
    rcases h with rfl | rfl <;> simp [eval, go, acc, he]
  · simp only [phase, he, if_false] at h
    rcases h with rfl | rfl <;> simp [eval, go, acc, he]

/-- The true normal-play outcome of any boundary with these endpoint runs. -/
theorem losing_iff_even_of_doubleEnds {w : Word} (h : DoubleEnds w) :
    Losing w ↔ w.length % 2 = 0 := by
  obtain ⟨m,rfl⟩ := h
  rw [exact_outcome]
  change eval q2 (m ++ [V,V]) = true ↔ _
  rw [eval_fold, vv_outcome (phase_fold (n := 2) (q := q2) (by simp [phase]) m)]
  simp only [List.length_cons, List.length_append, List.length_nil]
  omega

theorem doubleEnds_append {u v : Word} (hu : DoubleEnds u) (hv : DoubleEnds v) :
    DoubleEnds (u ++ v) := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  refine ⟨a ++ [V,V,H,H] ++ b, ?_⟩
  simp [List.append_assoc]

/-- The order of inputs is bottom to top, as in boundary-word concatenation. -/
theorem losing_meld_of_doubleEnds (words : List Word)
    (h : ∀ w ∈ words, DoubleEnds w ∧ Losing w) : Losing words.flatten := by
  have aux : ∀ (ws : List Word),
      (∀ w ∈ ws, DoubleEnds w ∧ Losing w) →
      (ws.flatten = [] ∨ DoubleEnds ws.flatten) ∧ ws.flatten.length % 2 = 0 := by
    intro ws
    induction ws with
    | nil => intro _; exact ⟨Or.inl rfl, rfl⟩
    | cons w ws ih =>
      intro ha
      have hw := ha w (by simp)
      have he := (losing_iff_even_of_doubleEnds hw.1).mp hw.2
      obtain ⟨hs, hp⟩ := ih (fun v hv => ha v (by simp [hv]))
      constructor
      · right
        rw [List.flatten_cons]
        rcases hs with hs | hs
        · simpa [hs] using hw.1
        · exact doubleEnds_append hw.1 hs
      · simp only [List.flatten_cons, List.length_append]
        omega
  obtain ⟨hs,he⟩ := aux words h
  rcases hs with hs | hs
  · rw [hs,exact_outcome]
    rfl
  · exact (losing_iff_even_of_doubleEnds hs).mpr he

/-- Every thick hook with row lengths (c repeated a times, b repeated r-a times)
is represented by its four run lengths b, r-a, c-b, a. The fields store their
respective excess over 2, 1, 1, 2. -/
structure ThickHook where
  lowerWidthExcess : Nat
  lowerRowsExcess : Nat
  widthGapExcess : Nat
  upperRowsExcess : Nat

def ThickHook.boundary (t : ThickHook) : Word :=
  List.replicate (2 + t.lowerWidthExcess) H ++
  List.replicate (1 + t.lowerRowsExcess) V ++
  List.replicate (1 + t.widthGapExcess) H ++
  List.replicate (t.upperRowsExcess + 2) V

private theorem repeat_add (n m : Nat) (a : Letter) :
    List.replicate (n+m) a = List.replicate n a ++ List.replicate m a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]; rfl

theorem ThickHook.doubleEnds (t : ThickHook) : DoubleEnds t.boundary := by
  refine ⟨List.replicate t.lowerWidthExcess H ++
    List.replicate (1 + t.lowerRowsExcess) V ++
    List.replicate (1 + t.widthGapExcess) H ++
    List.replicate t.upperRowsExcess V, ?_⟩
  unfold ThickHook.boundary
  rw [repeat_add (2 : Nat), repeat_add t.upperRowsExcess]
  simp [List.append_assoc]

/-- Every finite meld of losing thick hooks is losing in normal-play CRIM.
Includes the empty meld. -/
theorem losing_meld_thick_hooks (hooks : List ThickHook)
    (h : ∀ t ∈ hooks, Losing t.boundary) :
    Losing (hooks.map ThickHook.boundary).flatten := by
  apply losing_meld_of_doubleEnds
  intro w hw
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
  exact ⟨t.doubleEnds, h t ht⟩

#print axioms losing_iff_even_of_doubleEnds
#print axioms losing_meld_thick_hooks
/-- Boundary traversal with row widths listed from bottom to top.
The argument is the horizontal coordinate before traversing these rows. -/
def encodeRows (cur : Nat) : List Nat → Word
| [] => []
| w::ws => List.replicate (w-cur) H ++ V :: encodeRows w ws

def lastWidth (cur : Nat) : List Nat → Nat
| [] => cur
| w::ws => lastWidth w ws

theorem encodeRows_append (cur : Nat) (low high : List Nat) :
    encodeRows cur (low ++ high) =
      encodeRows cur low ++ encodeRows (lastWidth cur low) high := by
  induction low generalizing cur with
  | nil => rfl
  | cons w low ih => simp [encodeRows, lastWidth, ih, List.append_assoc]

theorem encodeRows_translate (offset cur : Nat) (rows : List Nat) :
    encodeRows (offset+cur) (rows.map (offset+·)) = encodeRows cur rows := by
  induction rows generalizing cur with
  | nil => rfl
  | cons w ws ih =>
    have h : offset + w - (offset + cur) = w - cur := by omega
    simp [encodeRows,h,ih]

/-- Row-width definition of the meld, with widths stored bottom first.
A weakly increasing positive list represents a Ferrers diagram. -/
def meldRows (low high : List Nat) : List Nat :=
  low ++ high.map (lastWidth 0 low + ·)

theorem encodeRows_meld (low high : List Nat) :
    encodeRows 0 (meldRows low high) = encodeRows 0 low ++ encodeRows 0 high := by
  rw [meldRows, encodeRows_append]
  simpa using congrArg (encodeRows 0 low ++ ·)
    (encodeRows_translate (lastWidth 0 low) 0 high)

def ThickHook.rows (t : ThickHook) : List Nat :=
  List.replicate (1 + t.lowerRowsExcess) (2 + t.lowerWidthExcess) ++
  List.replicate (t.upperRowsExcess + 2) (2 + t.lowerWidthExcess + (1 + t.widthGapExcess))

private theorem encode_equalRows (width n : Nat) (rows : List Nat) :
    encodeRows width (List.replicate n width ++ rows) =
      List.replicate n V ++ encodeRows width rows := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, encodeRows, ih]

theorem ThickHook.encode_rows (t : ThickHook) : encodeRows 0 t.rows = t.boundary := by
  rw [ThickHook.rows, ThickHook.boundary, Nat.add_comm 1 t.lowerRowsExcess,
    List.replicate_succ, List.cons_append, encodeRows, encode_equalRows,
    show t.upperRowsExcess + 2 = (t.upperRowsExcess + 1) + 1 from rfl,
    List.replicate_succ, encodeRows]
  rw [← List.append_nil (List.replicate (t.upperRowsExcess + 1) _), encode_equalRows]
  simp [encodeRows, List.append_assoc, Nat.add_comm, ← List.replicate_succ]
  rw [List.replicate_succ]
  rfl

def meldAllRows : List (List Nat) → List Nat
| [] => []
| w::ws => meldRows w (meldAllRows ws)

theorem encodeRows_meldAll (rows : List (List Nat)) :
    encodeRows 0 (meldAllRows rows) = (rows.map (encodeRows 0)).flatten := by
  induction rows with
  | nil => rfl
  | cons x xs ih => simp [meldAllRows, encodeRows_meld, ih]

theorem losing_row_meld_thick_hooks (hooks : List ThickHook)
    (h : ∀ t ∈ hooks, Losing (encodeRows 0 t.rows)) :
    Losing (encodeRows 0 (meldAllRows (hooks.map ThickHook.rows))) := by
  rw [encodeRows_meldAll, List.map_map]
  have e : (encodeRows 0 ∘ ThickHook.rows) = ThickHook.boundary := funext ThickHook.encode_rows
  rw [e]
  exact losing_meld_thick_hooks hooks (fun t ht => t.encode_rows ▸ h t ht)

#print axioms encodeRows_meld
#print axioms losing_row_meld_thick_hooks

/-- The usual inequalities on the parameters give one of the encoded thick hooks. -/
theorem thick_hook_of_parameters (c b r a : Nat) (hcb : b < c) (hb : 2 ≤ b)
    (hra : a < r) (ha : 2 ≤ a) :
    ∃ t : ThickHook, t.rows = List.replicate (r-a) b ++ List.replicate a c := by
  refine ⟨⟨b-2, r-a-1, c-b-1, a-2⟩, ?_⟩
  have hd₁ : 1 + (r-a-1) = r-a := by omega
  have hd₂ : 2 + (b-2) = b := by omega
  have hd₃ : a-2+2 = a := by omega
  have hd₄ : b + (1 + (c-b-1)) = c := by omega
  simp [ThickHook.rows, hd₁, hd₂, hd₃, hd₄]

/-- Conjecture 7 for a list of literal row sequences, with the original
inequalities c>b≥2 and r>a≥2 on every input. -/
theorem conjecture7 (hooks : List (List Nat))
    (h : ∀ rows ∈ hooks, (∃ c b r a : Nat, b < c ∧ 2 ≤ b ∧ a < r ∧ 2 ≤ a ∧
      rows = List.replicate (r-a) b ++ List.replicate a c) ∧ Losing (encodeRows 0 rows)) :
    Losing (encodeRows 0 (meldAllRows hooks)) := by
  rw [encodeRows_meldAll]
  apply losing_meld_of_doubleEnds
  intro w hw
  obtain ⟨rows, hr, rfl⟩ := List.mem_map.mp hw
  obtain ⟨⟨c, b, r, a, hc, hb, hr', ha, he⟩, hl⟩ := h rows hr
  obtain ⟨t, ht⟩ := thick_hook_of_parameters c b r a hc hb hr' ha
  refine ⟨?_, hl⟩
  rw [he, ← ht, t.encode_rows]
  exact t.doubleEnds

#print axioms conjecture7
end CrimMeld
