import Std
/-! Independent normal-play verification on H/V boundary words.
The finite certificate is checked by reduction: no native_decide, axioms or oracle. -/
namespace BoundaryGame
inductive Letter | H | V deriving DecidableEq
open Letter
abbrev Word := List Letter
inductive Q | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14 | q15 | q16 deriving DecidableEq
open Q
def go : Q → Letter → Q
| q0, H => q1
| q0, V => q0
| q1, H => q2
| q1, V => q3
| q2, H => q4
| q2, V => q5
| q3, H => q6
| q3, V => q7
| q4, H => q2
| q4, V => q8
| q5, H => q8
| q5, V => q2
| q6, H => q9
| q6, V => q10
| q7, H => q8
| q7, V => q3
| q8, H => q5
| q8, V => q5
| q9, H => q11
| q9, V => q12
| q10, H => q1
| q10, V => q13
| q11, H => q9
| q11, V => q14
| q12, H => q15
| q12, V => q9
| q13, H => q15
| q13, V => q10
| q14, H => q16
| q14, V => q12
| q15, H => q12
| q15, V => q12
| q16, H => q14
| q16, V => q9
def acc : Q → Bool
| q0 => true
| q1 => true
| q2 => true
| q3 => false
| q4 => true
| q5 => false
| q6 => false
| q7 => false
| q8 => false
| q9 => false
| q10 => true
| q11 => false
| q12 => false
| q13 => false
| q14 => true
| q15 => false
| q16 => true
def eval (q : Q) : Word → Bool
 | [] => acc q
 | b::w => eval (go q b) w
def target (w : Word) := eval q0 w
inductive Delete : Word → Word → Prop where
 | head (b w) : Delete (b::w) w
 | tail (b) {w v} (h : Delete w v) : Delete (b::w) (b::v)

theorem del_cons {q b w} :
 (∃ v, Delete (b::w) v ∧ eval q v = true) ↔
 eval q w = true ∨ ∃ v, Delete w v ∧ eval (go q b) v = true := by
 constructor
 · rintro ⟨v,hd,h⟩
   cases hd with
   | head => exact Or.inl h
   | tail b hd => exact Or.inr ⟨_,hd,h⟩
 · rintro (h|⟨v,hd,h⟩)
   · exact ⟨_,.head ..,h⟩
   · exact ⟨_,.tail _ hd,h⟩

abbrev S := Fin 155
def s0 : S := 0
private def aH : Array S := #[ 1, 3, 5, 1, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 10, 41, 43, 45, 12, 48, 49, 49, 51, 53, 55, 57, 16, 60, 61, 63, 18, 66, 67, 67, 22, 69, 69, 70, 72, 74, 75, 26, 78, 80, 80, 28, 83, 84, 86, 30, 89, 90, 90, 34, 92, 93, 95, 97, 98, 38, 100, 102, 45, 41, 43, 45, 106, 108, 45, 45, 45, 49, 111, 12, 112, 49, 53, 114, 115, 117, 119, 120, 57, 122, 124, 63, 60, 61, 63, 127, 129, 63, 63, 67, 132, 18, 133, 75, 135, 74, 72, 70, 138, 139, 74, 78, 80, 86, 83, 84, 86, 143, 145, 86, 86, 90, 148, 30, 149, 98, 33, 95, 93, 96, 151, 97, 100, 102, 45, 41, 41, 108, 108, 108, 45, 120, 52, 117, 115, 118, 154, 119, 122, 124, 63, 129, 138, 86, 145 ]
private def aV : Array S := #[ 2, 4, 6, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 40, 42, 44, 46, 47, 42, 50, 13, 52, 54, 56, 58, 59, 60, 62, 64, 65, 60, 67, 19, 68, 21, 21, 71, 73, 71, 76, 77, 79, 81, 81, 82, 83, 85, 87, 88, 83, 90, 31, 91, 33, 94, 96, 94, 97, 99, 101, 38, 103, 104, 44, 105, 107, 109, 46, 110, 46, 47, 104, 50, 47, 50, 113, 52, 116, 118, 116, 119, 121, 123, 57, 125, 126, 62, 63, 128, 130, 64, 131, 65, 126, 67, 65, 134, 136, 71, 137, 76, 137, 73, 140, 79, 81, 141, 142, 85, 86, 144, 146, 87, 147, 88, 142, 90, 88, 150, 92, 151, 97, 151, 96, 98, 101, 38, 103, 42, 104, 152, 109, 152, 110, 153, 114, 154, 119, 154, 118, 120, 123, 57, 125, 129, 137, 141, 145 ]
def advance (s : S) (b : Letter) : S := (match b with | H => aH | V => aV)[s.val]!
private def Gs : Array Nat := #[ 82967, 82967, 10337, 82967, 10337, 776, 1285, 10337, 776, 1285, 2272, 69778, 178, 8305, 776, 1285, 2272, 69778, 178, 8305, 776, 268, 50181, 49672, 1285, 268, 268, 1285, 2272, 69778, 178, 8305, 776, 268, 50181, 49672, 1285, 268, 268, 1285, 69778, 178, 178, 77842, 10337, 79936, 71810, 8305, 178, 178, 178, 776, 268, 50181, 49672, 1285, 268, 268, 1285, 69778, 178, 77842, 10337, 79936, 71810, 8305, 178, 178, 49672, 1285, 50181, 50688, 776, 1285, 49672, 50689, 49672, 1285, 1285, 268, 1285, 268, 69778, 178, 77842, 10337, 79936, 71810, 8305, 178, 178, 49672, 1285, 50181, 50688, 776, 1285, 49672, 50689, 1285, 1285, 268, 1285, 71810, 8305, 79936, 2272, 69778, 178, 8305, 79937, 178, 178, 49672, 1285, 50181, 50688, 776, 1285, 49672, 50689, 1285, 1285, 268, 1285, 71810, 8305, 2272, 69778, 178, 8305, 79937, 178, 178, 49672, 268, 1285, 268, 1285, 268, 50689, 71810, 8305, 2272, 69778, 178, 8305, 79937, 178, 178, 49672, 268, 178, 49672, 268 ]
def G (s : S) : Nat := Gs[s.val]!
private def Ds : Array Nat := #[ 0, 82967, 82967, 82967, 93303, 93303, 10337, 93303, 94079, 11621, 83743, 12141, 1805, 1285, 94079, 11621, 86015, 81919, 1983, 9589, 85239, 80115, 72698, 79351, 2290, 78067, 8435, 8305, 86015, 81919, 1983, 9589, 86015, 80383, 122879, 129023, 3575, 78335, 8703, 9589, 11117, 50957, 50957, 53229, 120735, 51135, 59261, 1293, 50445, 1293, 1293, 86015, 80383, 122879, 129023, 3575, 78335, 8703, 9589, 80895, 51135, 131071, 131071, 131071, 131071, 9597, 50623, 1471, 71095, 80114, 80890, 80383, 130295, 129787, 81399, 80382, 81399, 8435, 78002, 10483, 178, 8435, 80895, 51135, 131071, 131071, 131071, 131071, 9597, 50623, 1471, 120767, 81399, 131071, 131071, 131071, 131071, 131071, 131071, 9719, 79287, 10751, 1463, 58237, 50957, 51135, 128799, 61293, 130893, 122767, 51135, 50437, 1285, 120767, 81399, 131071, 131071, 131071, 131071, 131071, 131071, 9719, 79287, 10751, 1463, 130047, 59261, 131071, 131071, 131071, 131071, 131071, 50615, 1463, 73143, 80115, 80115, 130803, 129786, 130803, 80383, 130047, 59261, 131071, 131071, 131071, 131071, 131071, 50615, 1463, 122815, 131071, 130893, 122815, 131071 ]
def D (s : S) : Nat := Ds[s.val]!
private def fmts : Array Nat := #[ 0, 3, 1, 3, 3, 2, 1, 3, 3, 3, 2, 1, 2, 1, 3, 3, 3, 3, 3, 3, 2, 1, 2, 1, 2, 1, 2, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 2, 1, 2, 1, 2, 1, 1, 2, 2, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 2, 2, 1, 2, 1, 2, 2, 1, 1, 2, 1, 2, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 2, 1, 2, 1, 1, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 2, 1, 1, 2, 2, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 3, 3 ]
def fmt (s : S) : Nat := fmts[s.val]!
private def paritys : Array Nat := #[ 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0 ]
def parity (s : S) : Nat := paritys[s.val]!
def num : Q → Nat
| q0 => 0
| q1 => 1
| q2 => 2
| q3 => 3
| q4 => 4
| q5 => 5
| q6 => 6
| q7 => 7
| q8 => 8
| q9 => 9
| q10 => 10
| q11 => 11
| q12 => 12
| q13 => 13
| q14 => 14
| q15 => 15
| q16 => 16
def check (m : Nat) (q : Q) := m.testBit (num q)
def letOf (b : Bool) : Letter := if b then V else H
def pos : Q → Fin 17
| q0 => 0
| q1 => 1
| q2 => 2
| q3 => 3
| q4 => 4
| q5 => 5
| q6 => 6
| q7 => 7
| q8 => 8
| q9 => 9
| q10 => 10
| q11 => 11
| q12 => 12
| q13 => 13
| q14 => 14
| q15 => 15
| q16 => 16
instance : Inhabited Q := ⟨q0⟩
def ofPos (i : Fin 17) : Q := #[ q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16 ][i.val]!
theorem pos_recover (q : Q) : ofPos (pos q) = q := by cases q <;> rfl
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem checked_g : ∀ (s : S) (bb : Bool) (i : Fin 17), let b := letOf bb; let q := ofPos i; check (G (advance s b)) q = check (G s) (go q b) := by decide +kernel
theorem g_tr (s : S) (b : Letter) : check (G (advance s b)) = fun q => check (G s) (go q b) := by
 funext q; cases b with
 | H => simpa only [pos_recover] using checked_g s false (pos q)
 | V => simpa only [pos_recover] using checked_g s true (pos q)
private theorem checked_d : ∀ (s : S) (bb : Bool) (i : Fin 17), let b := letOf bb; let q := ofPos i; check (D (advance s b)) q = (check (G s) q || check (D s) (go q b)) := by decide +kernel
theorem d_tr (s : S) (b : Letter) : check (D (advance s b)) = fun q => (check (G s) q || check (D s) (go q b)) := by
 funext q; cases b with
 | H => simpa only [pos_recover] using checked_d s false (pos q)
 | V => simpa only [pos_recover] using checked_d s true (pos q)

def scan : Word → S
 | [] => s0
 | b::w => advance (scan w) b

theorem eval_scan (w : Word) (q : Q) : eval q w = check (G (scan w)) q := by
 induction w generalizing q with
 | nil => cases q <;> rfl
 | cons b w ih => simp only [scan,g_tr,eval,ih]

theorem del_scan (w : Word) (q : Q) :
 (∃ v, Delete w v ∧ eval q v = true) ↔ check (D (scan w)) q = true := by
 induction w generalizing q with
 | nil =>
   constructor
   · rintro ⟨v,h,_⟩; cases h
   · intro hc; cases q <;> contradiction
 | cons b w ih => rw [del_cons,ih,eval_scan,scan,d_tr]; simp

def formStep (n : Nat) (b : Letter) : Nat :=
 if n = 0 then (if b = V then 1 else 3)
 else if n = 3 then 3 else if b = V then 1 else 2
def form : Word → Nat
| [] => 0
| b::w => formStep (form w) b
theorem fmt_tr (s : S) (b : Letter) : fmt (advance s b) = formStep (fmt s) b := by
 have h : ∀ (s : S) (b : Bool), fmt (advance s (letOf b)) = formStep (fmt s) (letOf b) := by decide +kernel
 cases b with
 | H => exact h s false
 | V => exact h s true
theorem fmt_scan (w : Word) : fmt (scan w) = form w := by
 induction w with
 | nil => rfl
 | cons b w ih => simp [scan,form,fmt_tr,ih]
theorem parity_tr (s : S) (b : Letter) : parity (advance s b) = (parity s + 1)%2 := by
 have h : ∀ (s : S) (b : Bool), parity (advance s (letOf b)) = (parity s + 1)%2 := by decide +kernel
 cases b with
 | H => exact h s false
 | V => exact h s true
theorem parity_scan (w : Word) : parity (scan w) = w.length%2 := by
 induction w with
 | nil => rfl
 | cons b w ih => simp [scan,parity_tr,ih]
theorem certificate (s : S) (h : fmt s = 0 ∨ fmt s = 2) :
 (check (G s) q0 = !check (D s) q0) ∧
 (check (G s) q0 = true → parity s = 0) := by
 have hh : ∀ s : S, (fmt s = 0 ∨ fmt s = 2) → (check (G s) q0 = !check (D s) q0) ∧ (check (G s) q0 = true → parity s = 0) := by decide +kernel
 exact hh s h

/-- Remove a suffix of H's and a prefix of V's. -/
def trimR : Word → Word
| [] => []
| H::w => match trimR w with
  | [] => []
  | x::xs => H::x::xs
| V::w => V::trimR w
def trimL : Word → Word
| [] => []
| H::w => H::w
| V::w => trimL w
def norm (w : Word) := trimL (trimR w)
theorem trimR_eval (w : Word) (q : Q) : eval q (trimR w) = eval q w := by
 induction w generalizing q with
 | nil => rfl
 | cons b w ih =>
   cases b with
   | V => exact ih _
   | H =>
     cases he : trimR w with
     | nil =>
       have h := ih (go q H)
       rw [he] at h
       simp only [trimR,he,eval]
       rw [←h]
       cases q <;> rfl
     | cons x xs =>
       simpa only [trimR,he,eval] using ih (go q H)
theorem trimL_eval (w : Word) : eval q0 (trimL w) = eval q0 w := by
 induction w with
 | nil => rfl
 | cons b w ih => cases b with
   | H => rfl
   | V => exact ih
theorem norm_target (w : Word) : target (norm w) = target w := by
  simp [target,norm,trimL_eval,trimR_eval]

theorem trimR_fmt (w : Word) : trimR w = [] ∨ form (trimR w) = 1 ∨ form (trimR w) = 2 := by
 induction w with
 | nil => exact Or.inl rfl
 | cons b w ih =>
   rcases ih with he|he|he
   · cases b <;> simp [trimR,he,form,formStep]
   all_goals
     cases hx : trimR w with
     | nil => simp [hx,form] at he
     | cons x xs =>
       rw [hx] at he
       cases b <;> simp [trimR,hx,form,formStep] at he ⊢ <;> first | omega | simp_all
theorem trimL_fmt (w : Word) (h : w = [] ∨ form w = 1 ∨ form w = 2) :
 form (trimL w) = 0 ∨ form (trimL w) = 2 := by
 induction w with
 | nil => exact Or.inl rfl
 | cons b w ih =>
   cases b with
   | H =>
     change form (H::w) = 0 ∨ form (H::w) = 2
     rcases h with h|h|h
     · contradiction
     · simp only [form,formStep] at h
       split at h <;> simp_all <;> split at h <;> simp_all
     · exact Or.inr h
   | V =>
     apply ih
     cases w with
     | nil => exact Or.inl rfl
     | cons x xs =>
       cases x <;> by_cases hz : form xs = 0 <;> by_cases ht : form xs = 3 <;>
         simp_all [form,formStep]

theorem norm_fmt (w : Word) : form (norm w) = 0 ∨ form (norm w) = 2 :=
 trimL_fmt _ (trimR_fmt w)

theorem trimR_len (w : Word) : (trimR w).length ≤ w.length := by
 induction w with
 | nil => exact Nat.le_refl _
 | cons b w ih =>
   cases b with
   | V => simpa [trimR] using ih
   | H => cases he : trimR w <;> simp [he,trimR] at ih ⊢ <;> omega
theorem trimL_len (w : Word) : (trimL w).length ≤ w.length := by
 induction w with
 | nil => exact Nat.le_refl _
 | cons b w ih => cases b <;> simp [trimL] <;> omega
theorem norm_len (w : Word) : (norm w).length ≤ w.length :=
 Nat.le_trans (trimL_len _) (trimR_len _)
theorem del_len {w v} (h : Delete w v) : v.length < w.length := by
 induction h <;> simp_all

/-- Actual moves always delete a letter from the stripped boundary. We leave the
result raw: at the next move it is stripped, giving exactly the same game. -/
def Move (w v : Word) := Delete (norm w) v
theorem move_len {w v} (h : Move w v) : v.length < w.length :=
 Nat.lt_of_lt_of_le (del_len h) (norm_len w)
def Losing (w : Word) : Prop := ∀ v, (h : Move w v) → ¬ Losing v
termination_by w.length
decreasing_by exact move_len h

theorem exact_outcome (w : Word) : Losing w ↔ target w = true := by
 induction hn : w.length using Nat.strongRecOn generalizing w with
 | ind n ih =>
   have step {v} (h : Move w v) : Losing v ↔ target v = true :=
     ih _ (hn ▸ move_len h) _ rfl
   have hf := norm_fmt w
   rw [←fmt_scan] at hf
   have hc := (certificate _ hf).1
   have he := eval_scan (norm w) q0
   have hd := del_scan (norm w) q0
   change target (norm w) = _ at he
   rw [norm_target] at he
   rw [Losing,he,hc]
   constructor
   · intro h
     cases hy : check (D (scan (norm w))) q0 with
     | false => rfl
     | true =>
       obtain ⟨v,hm,hv⟩ := hd.mpr hy
       exact False.elim (h _ hm ((step hm).mpr hv))
   · intro h v hm hv
     have hy := hd.mp ⟨v,hm,(step hm).mp hv⟩
     simp [hy] at h

theorem even_length_of_losing {w : Word} (h : Losing w) : (norm w).length % 2 = 0 := by
 have hf := norm_fmt w
 rw [←fmt_scan] at hf
 have hh := (exact_outcome w).mp h
 rw [←norm_target w] at hh
 change eval q0 (norm w) = true at hh
 rw [eval_scan] at hh
 exact (parity_scan _).symm.trans ((certificate _ hf).2 hh)

theorem count_total (w : Word) : w.count H + w.count V = w.length := by
 induction w with
 | nil => rfl
 | cons x xs ih => cases x <;> simp <;> omega

/-- Dyson rank, in the signed largest-width-minus-number-of-rows convention. -/
def dysonRank (w : Word) : Int := ((norm w).count H : Int) - ((norm w).count V : Int)
theorem even_dyson_rank {w : Word} (h : Losing w) : dysonRank w % 2 = 0 := by
 have hl := even_length_of_losing h
 have hc := count_total (norm w)
 unfold dysonRank
 omega

#print axioms exact_outcome
#print axioms even_length_of_losing
#print axioms even_dyson_rank
end BoundaryGame
