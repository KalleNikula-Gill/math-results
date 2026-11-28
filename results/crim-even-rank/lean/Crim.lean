import Std

/-! A block (i,j) denotes H^(i+1) V^(j+1). All lists are legal boundaries. -/
namespace Crim
abbrev B := Nat × Nat
abbrev W := List B
def size (w : W) : Nat := (w.map (fun p => p.1 + p.2 + 2)).sum
@[simp] theorem size_append (u v : W) : size (u++v) = size u + size v := by
  simp [size]
@[simp] theorem size_cons (x : B) (u : W) : size (x::u) = x.1 + x.2 + 2 + size u := by
  simp [size]
@[simp] theorem size_nil : size [] = 0 := rfl

/-- All column and row deletions. The last four constructors implement merging or stripping
when a run of length one disappears. -/
inductive Move : W → W → Prop where
| col (u v : W) (a b : Nat) : Move (u ++ (a+1,b)::v) (u ++ (a,b)::v)
| row (u v : W) (a b : Nat) : Move (u ++ (a,b+1)::v) (u ++ (a,b)::v)
| colMerge (u v : W) (c d b : Nat) :
    Move (u ++ (c,d)::(0,b)::v) (u ++ (c,d+b+1)::v)
| rowMerge (u v : W) (a c d : Nat) :
    Move (u ++ (a,0)::(c,d)::v) (u ++ (a+c+1,d)::v)
| left (b : Nat) (v : W) : Move ((0,b)::v) v
| right (u : W) (a : Nat) : Move (u ++ [(a,0)]) u

theorem decreases {w v} (h : Move w v) : size v < size w := by
  cases h <;> simp <;> omega

def L (p : B) : Bool := p.1 == 0 && p.2 % 2 == 0
def R (p : B) : Bool := p.2 == 0 && p.1 % 2 == 0

def run (t : B → Bool) : W → Nat
| [] => 0
| p::v => if t p then run t v + 1 else 0

theorem run_le (t) (v : W) : run t v ≤ v.length := by
  induction v with
  | nil => simp [run]
  | cons x v ih => simp only [run,List.length_cons]; split <;> omega

theorem run_snoc (t) (v : W) (p : B) :
    run t (v ++ [p]) = if run t v = v.length ∧ t p = true then v.length+1 else run t v := by
  induction v with
  | nil => simp [run]
  | cons x v ih =>
    cases h : t x <;> simp [run,h,ih] <;> split <;> simp_all

def f (v : W) := min v.length (run L v + run R v.reverse)

private theorem add_cap (n l r : Nat) (b : Bool) :
    min (n+1) (l+1 + (if r = n ∧ b = true then n+1 else r)) = min n (l+r)+1 := by
  split <;> omega

theorem f_left {p : B} (v : W) (h : L p = true) : f (p::v) = f v + 1 := by
  simp only [f,List.length_cons,run,h,if_true,List.reverse_cons,run_snoc,List.length_reverse]
  exact add_cap _ _ _ _

theorem f_right (v : W) {p : B} (h : R p = true) : f (v++[p]) = f v + 1 := by
  simp only [f,List.length_append,List.length_cons,List.length_nil,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,run,h,if_true,run_snoc]
  rw [Nat.add_comm (ite _ _ _), Nat.add_comm (run L v)]
  exact add_cap _ _ _ _

inductive Peel : W → W → Prop where
| left (b) (v : W) (he : b % 2 = 0) : Peel ((0,b)::v) v
| right (u : W) (a) (he : a % 2 = 0) : Peel (u++[(a,0)]) u

theorem peel_move {w v} (h : Peel w v) : Move w v := by
  cases h with
  | left => apply Move.left
  | right => apply Move.right

theorem peel_f {w v} (h : Peel w v) : f w = f v + 1 := by
  cases h with
  | left b v he => apply f_left; simp [L,he]
  | right u a he => apply f_right; simp [R,he]

theorem peel_iff {w v} (h : Move w v) : Peel w v ↔ size w % 2 = size v % 2 := by
  constructor
  · intro hp; cases hp <;> simp <;> omega
  · intro he
    cases h with
    | left b v => apply Peel.left; simp at he; omega
    | right u a => apply Peel.right; simp at he; omega
    | _ => simp at he; omega

theorem has_peel (w : W) : (∃ v, Peel w v) ↔ f w > 0 := by
  constructor
  · rintro ⟨v,h⟩; have := peel_f h; omega
  · intro hp
    have hh : run L w > 0 ∨ run R w.reverse > 0 := by unfold f at hp; omega
    rcases hh with hl | hr
    · cases w with
      | nil => simp [run] at hl
      | cons x w =>
        rcases x with ⟨a,b⟩
        have hh : L (a,b) = true := by cases ht : L (a,b) <;> simp_all [run]
        simp [L] at hh
        rcases hh with ⟨rfl,he⟩
        exact ⟨_,Peel.left _ _ he⟩
    · cases hx : w.reverse with
      | nil => simp [hx,run] at hr
      | cons x u =>
        rcases x with ⟨a,b⟩
        have hh : R (a,b) = true := by cases ht : R (a,b) <;> simp_all [run]
        simp [R] at hh
        rcases hh with ⟨rfl,he⟩
        have eq := congrArg List.reverse hx
        simp at eq
        rw [eq]
        exact ⟨_,Peel.right _ _ he⟩

/-- Normal-play semantics, independent of the proposed invariant. -/
def Losing (w : W) : Prop := ∀ v, (h : Move w v) → ¬ Losing v
termination_by size w
decreasing_by exact decreases h

def Good (w : W) := size w % 2 = 0 ∧ f w % 2 = 0

theorem classification
    (oddMove : ∀ w, size w % 2 = 1 → ∃ v, Move w v ∧ Good v) (w : W) :
    Losing w ↔ Good w := by
  induction hn : size w using Nat.strongRecOn generalizing w with
  | ind n ih =>
    have step {v} (h : Move w v) : Losing v ↔ Good v :=
      ih (size v) (hn ▸ decreases h) v rfl
    rw [Losing]
    constructor
    · intro lose
      have ev : size w % 2 = 0 := by
        apply Classical.byContradiction; intro ho
        obtain ⟨v,h,hg⟩ := oddMove w (by omega)
        exact lose v h ((step h).mpr hg)
      refine ⟨ev,?_⟩
      apply Classical.byContradiction; intro hf
      obtain ⟨v,h⟩ := (has_peel w).mpr (by omega)
      have hm := peel_move h
      have hp := (peel_iff hm).mp h
      have he := peel_f h
      exact lose v hm ((step hm).mpr ⟨by omega,by omega⟩)
    · rintro ⟨hs,hf⟩ v hm hv
      obtain ⟨hse,hfe⟩ := (step hm).mp hv
      have hp := peel_f ((peel_iff hm).mpr (by omega))
      omega

#print axioms peel_iff
#print axioms has_peel
#print axioms classification
end Crim
