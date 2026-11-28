import ParitySelfConjugate
import BoundaryGame

set_option warningAsError true
namespace CRIMNine
open BoundaryGame Letter Q

def encode : Blocks → Word
  | [] => []
  | (a,b)::w => List.replicate (a+1) H ++ List.replicate (b+1) V ++ encode w

theorem encode_append (u v : Blocks) : encode (u++v) = encode u ++ encode v := by
  induction u with
  | nil => rfl
  | cons p u ih => cases p; simp [encode,ih,List.append_assoc]

def after (q : Q) : Word → Q
  | [] => q
  | x::w => after (go q x) w

theorem after_append (q : Q) (u v : Word) : after q (u++v) = after (after q u) v := by
  induction u generalizing q <;> simp_all [after]

theorem eval_after (q : Q) (w : Word) : eval q w = acc (after q w) := by
  induction w generalizing q <;> simp_all [after,eval]

def steps (x : Letter) (k : ℕ) (q : Q) := after q (List.replicate k x)

theorem steps_add (x : Letter) (a b : ℕ) (q : Q) :
    steps x (a+b) q = steps x b (steps x a q) := by
  simp only [steps,List.replicate_add,after_append]

theorem steps_odd (x : Letter) (d : ℕ) (q : Q) :
    steps x (2*d+1) q = if d=0 then steps x 1 q else steps x 3 q := by
  cases d with
  | zero => rfl
  | succ d =>
    suffices steps x (2*(d+1)+1) q = steps x 3 q by simpa
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [show 2*(d+1+1)+1 = (2*(d+1)+1)+2 by omega,steps_add,ih]
      cases x <;> cases q <;> rfl

def source (q : Q) : Prop := q = q0 ∨ q = q3 ∨ q = q10
def output (q : Q) : Prop := q = q3 ∨ q = q10 ∨ q = q14 ∨ q = q8 ∨ q = q9 ∨ q = q2

theorem left_step (q : Q) (h : source q) (d : ℕ) :
    let x := steps V (2*d+1) (go q H)
    source x ∧ output x ∧ acc x = !acc q := by
  change source (steps V (2*d+1) (go q H)) ∧
    output (steps V (2*d+1) (go q H)) ∧ acc (steps V (2*d+1) (go q H)) = !acc q
  rw [steps_odd]
  rcases h with rfl|rfl|rfl <;> split <;> unfold source output <;> decide

theorem right_step (q : Q) (h : output q) (d : ℕ) :
    let x := go (steps H (2*d+1) q) V
    output x ∧ acc x = !acc q := by
  change output (go (steps H (2*d+1) q) V) ∧ acc (go (steps H (2*d+1) q) V) = !acc q
  rw [steps_odd]
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> split <;> unfold output <;> decide

theorem after_stack {w : Blocks} (hs : OddStack w) (q : Q) (hq : source q) :
    output (after q (encode w)) ∧ acc (after q (encode w)) = !acc q := by
  induction hs generalizing q with
  | center => exact (left_step q hq 0).2
  | @layer d w hs ih =>
    obtain ⟨hq', _, he⟩ := left_step q hq d
    obtain ⟨hw, he'⟩ := ih _ hq'
    obtain ⟨ho, hg⟩ := right_step _ hw d
    have hex : after q (encode ((0,2*d)::(w ++ [(2*d,0)]))) =
        go (steps H (2*d+1) (after (steps V (2*d+1) (go q H)) (encode w))) V := by
      change after q (H::(List.replicate (2*d+1) V ++ encode (w++[(2*d,0)]))) = _
      rw [encode_append]
      simp only [after,after_append]
      simp only [encode, List.replicate_succ, List.replicate_zero,List.append_nil, steps,after_append,after]
    rw [hex]
    exact ⟨ho, by rw [hg,he',he]; cases acc q <;> rfl⟩

/-- The forward game implication into winning for every defined odd stack.
Normal play is the independently verified well-founded boundary game. -/
theorem odd_stack_winning {w : Blocks} (h : OddStack w) : ¬ Losing (encode w) := by
  intro hl
  have hh := (after_stack h q0 (Or.inl rfl)).2
  have hl' := (exact_outcome _).mp hl
  rw [target,eval_after,hh] at hl'
  contradiction

theorem odd_stack_has_winning_move {w : Blocks} (h : OddStack w) :
    ∃ v, Move (encode w) v ∧ Losing v := by
  have hn := odd_stack_winning h
  rw [Losing] at hn
  by_contra hh
  exact hn (fun v hm hl => hh ⟨v,hm,hl⟩)

#print axioms odd_stack_has_winning_move
#print axioms odd_stack_winning
end CRIMNine
