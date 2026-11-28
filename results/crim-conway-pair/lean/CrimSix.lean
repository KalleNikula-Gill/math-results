import Std
set_option warningAsError true
/-! Independent misère-play verification on H/V boundary words.
The finite certificate is checked by reduction: no native_decide, axioms or oracle. -/
namespace CrimSix
inductive Letter | H | V deriving DecidableEq
open Letter
abbrev Word := List Letter
inductive Q | q0 | q1 | q2 | q3 | q4 | q5 | q6 | q7 | q8 | q9 | q10 | q11 | q12 | q13 | q14 | q15 deriving DecidableEq
open Q
def go : Q → Letter → Q
| q0, H => q1
| q0, V => q0
| q1, H => q2
| q1, V => q3
| q2, H => q4
| q2, V => q4
| q3, H => q5
| q3, V => q1
| q4, H => q2
| q4, V => q6
| q5, H => q7
| q5, V => q8
| q6, H => q9
| q6, V => q4
| q7, H => q10
| q7, V => q11
| q8, H => q1
| q8, V => q12
| q9, H => q6
| q9, V => q2
| q10, H => q7
| q10, V => q13
| q11, H => q14
| q11, V => q13
| q12, H => q14
| q12, V => q8
| q13, H => q15
| q13, V => q11
| q14, H => q11
| q14, V => q11
| q15, H => q13
| q15, V => q7
def acc : Q → Bool
| q0 => false
| q1 => false
| q2 => false
| q3 => true
| q4 => false
| q5 => true
| q6 => true
| q7 => true
| q8 => false
| q9 => true
| q10 => true
| q11 => false
| q12 => false
| q13 => false
| q14 => false
| q15 => false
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

abbrev S := Fin 135
def s0 : S := 0
private def aH : Array S := #[ 1, 3, 5, 1, 8, 10, 12, 14, 16, 18, 5, 21, 23, 25, 27, 29, 8, 32, 34, 36, 38, 40, 42, 44, 46, 47, 48, 14, 50, 52, 54, 56, 57, 59, 61, 63, 64, 65, 66, 66, 21, 68, 70, 70, 23, 72, 74, 25, 25, 77, 78, 80, 82, 84, 85, 86, 87, 32, 89, 91, 91, 34, 93, 95, 36, 36, 38, 42, 99, 101, 42, 42, 48, 48, 46, 12, 48, 105, 50, 107, 109, 109, 52, 111, 113, 54, 54, 56, 59, 58, 117, 59, 59, 65, 65, 63, 18, 119, 70, 68, 21, 121, 121, 122, 25, 77, 80, 79, 126, 80, 80, 86, 86, 84, 29, 31, 32, 128, 92, 38, 38, 101, 42, 42, 49, 50, 130, 110, 117, 132, 126, 90, 101, 101, 108 ]
private def aV : Array S := #[ 2, 4, 6, 7, 9, 11, 13, 15, 17, 19, 20, 22, 24, 26, 28, 30, 31, 33, 35, 37, 39, 41, 43, 45, 39, 45, 13, 49, 51, 53, 55, 56, 58, 60, 62, 56, 62, 19, 20, 20, 67, 69, 67, 71, 24, 73, 75, 76, 76, 77, 79, 81, 83, 77, 83, 30, 31, 88, 90, 88, 92, 35, 94, 96, 93, 93, 97, 98, 100, 102, 103, 43, 104, 45, 97, 104, 104, 49, 106, 108, 106, 110, 53, 112, 114, 111, 111, 115, 59, 116, 117, 118, 60, 65, 62, 115, 65, 120, 67, 69, 71, 69, 69, 123, 76, 124, 80, 125, 126, 127, 81, 86, 83, 124, 86, 87, 92, 90, 91, 39, 97, 129, 43, 103, 105, 110, 108, 109, 131, 133, 134, 128, 102, 129, 130 ]
def advance (s : S) (b : Letter) : S := (match b with | H => aH | V => aV)[s.val]!
private def Gs : Array Nat := #[ 1768, 1768, 32786, 1768, 32786, 8453, 76, 32786, 8453, 76, 32786, 7713, 530, 530, 8453, 76, 32786, 7713, 530, 530, 76, 16584, 24961, 325, 76, 325, 76, 32786, 7713, 530, 530, 76, 16584, 24961, 325, 76, 325, 76, 530, 530, 7712, 32786, 39968, 39969, 530, 4657, 530, 530, 530, 76, 16584, 24961, 325, 76, 325, 76, 530, 7712, 32786, 39968, 39969, 530, 4657, 530, 530, 530, 325, 24960, 8453, 76, 24712, 24961, 76, 325, 325, 76, 76, 530, 7712, 32786, 39968, 39969, 530, 4657, 530, 530, 530, 325, 24960, 8453, 76, 24712, 24961, 76, 325, 325, 76, 4657, 39968, 32786, 7713, 530, 530, 35842, 530, 325, 24960, 8453, 76, 24712, 24961, 76, 325, 325, 76, 4657, 7713, 530, 35842, 76, 325, 325, 24961, 24712, 4657, 7713, 530, 35842, 325, 4657, 325, 4657, 76, 325, 4657 ]
def G (s : S) : Nat := Gs[s.val]!
private def Ds : Array Nat := #[ 0, 1768, 1768, 1768, 34554, 34554, 32786, 34554, 43007, 32862, 10221, 41311, 8525, 76, 43007, 32862, 43007, 49023, 9055, 606, 40499, 48951, 7807, 33298, 7731, 530, 530, 43007, 49023, 9055, 606, 40575, 65535, 32767, 33623, 7807, 855, 606, 25037, 25037, 57823, 32749, 25567, 25567, 8517, 333, 16845, 325, 333, 40575, 65535, 32767, 33623, 7807, 855, 606, 25567, 65535, 65535, 65535, 65535, 9047, 4989, 17375, 855, 863, 40498, 40575, 57082, 65459, 40823, 40575, 4659, 4659, 7730, 37427, 4659, 25567, 65535, 65535, 65535, 65535, 9047, 4989, 17375, 855, 863, 40823, 65535, 65535, 65535, 65535, 65535, 4735, 4983, 8055, 37503, 25037, 25567, 32749, 57823, 65005, 65005, 29693, 333, 40823, 65535, 65535, 65535, 65535, 65535, 4735, 4983, 8055, 37503, 29693, 65535, 65535, 65535, 40499, 40499, 65210, 40574, 40823, 29693, 65535, 65535, 65535, 65535, 60879, 65535, 65535, 65459, 65211, 65535 ]
def D (s : S) : Nat := Ds[s.val]!
private def fmts : Array Nat := #[ 0, 3, 1, 3, 3, 2, 1, 3, 3, 3, 2, 1, 2, 1, 3, 3, 3, 3, 3, 3, 1, 2, 1, 2, 1, 2, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 2, 1, 2, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 2, 2, 1, 3, 3, 3, 3, 3, 1, 3, 3, 2, 1, 3 ]
def fmt (s : S) : Nat := fmts[s.val]!
private def paritys : Array Nat := #[ 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1 ]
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
def check (m : Nat) (q : Q) := m.testBit (num q)
def letOf (b : Bool) : Letter := if b then V else H
def pos : Q → Fin 16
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
instance : Inhabited Q := ⟨q0⟩
def ofPos (i : Fin 16) : Q := #[ q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15 ][i.val]!
theorem pos_recover (q : Q) : ofPos (pos q) = q := by cases q <;> rfl
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem checked_g : ∀ (s : S) (bb : Bool) (i : Fin 16), let b := letOf bb; let q := ofPos i; check (G (advance s b)) q = check (G s) (go q b) := by decide +kernel
theorem g_tr (s : S) (b : Letter) : check (G (advance s b)) = fun q => check (G s) (go q b) := by
 funext q; cases b with
 | H => simpa only [pos_recover] using checked_g s false (pos q)
 | V => simpa only [pos_recover] using checked_g s true (pos q)
private theorem checked_d : ∀ (s : S) (bb : Bool) (i : Fin 16), let b := letOf bb; let q := ofPos i; check (D (advance s b)) q = (check (G s) q || check (D s) (go q b)) := by decide +kernel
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
 (check (G s) q0 = (decide (fmt s = 2) && !check (D s) q0)) ∧
 (check (G s) q0 = true → parity s = 0) := by
 have hh : ∀ s : S, (fmt s = 0 ∨ fmt s = 2) → (check (G s) q0 = (decide (fmt s = 2) && !check (D s) q0)) ∧ (check (G s) q0 = true → parity s = 0) := by decide +kernel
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
def Losing (w : Word) : Prop := form (norm w) = 2 ∧ ∀ v, (h : Move w v) → ¬ Losing v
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
   rw [Losing,he,hc,fmt_scan]
   simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true']
   apply and_congr_right
   intro _
   constructor
   · intro h
     cases hy : check (D (scan (norm w))) q0 with
     | false => rfl
     | true =>
       obtain ⟨v,hm,hv⟩ := hd.mpr hy
       exact False.elim (h _ hm ((step hm).mpr hv))
   · intro h v hm hv
     have hy := hd.mp ⟨v,hm,(step hm).mp hv⟩
     rw [hy] at h; contradiction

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
end CrimSix
