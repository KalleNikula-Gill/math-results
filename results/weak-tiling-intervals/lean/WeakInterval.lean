import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.Basic

namespace WeakInterval

/-- The two CRT masks, in *even* integer cells (not the threefold-interleaved mask). -/
def mask (second : Bool) : List ℤ :=
  (List.range 2).flatMap (fun i => (List.range 3).flatMap (fun j =>
    (List.range 5).map (fun k => Int.ofNat (2 * ((if second then 450*i + 300*j + 576*k
                         else 225*i + 100*j + 2880*k) % 900)))))

inductive Phase where | one | two | three deriving DecidableEq

def cells : Phase → List ℤ
  | .one => mask false
  | .two => mask true
  | .three => (mask false).map (fun d => if d = 0 then 1800 else d)

def weight (n : ℤ) : Nat :=
  match ((n % 1800).toNat / 2).gcd 900 with
  | 1 | 2 | 4 => 10
  | 3 | 9 => 8
  | 15 | 75 => 12
  | 30 | 60 => 45
  | 90 => 60
  | 900 => 240
  | _ => 0
theorem anchor : weight 0 = 240 := by decide

theorem mask_facts (p : Phase) : (cells p).Nodup ∧ (cells p).length = 30 := by
  cases p <;> decide

private theorem cyclic (p : Phase) : ∀ t : Fin 1800,
    ((cells p).map (fun d => weight ((t.val : ℤ) - d))).sum = 240 := by
  cases p <;> native_decide

theorem lattice_cover (p : Phase) (n : ℤ) :
    ((cells p).map (fun d => weight (n-d))).sum = 240 := by
  let t : Fin 1800 := ⟨(n % 1800).toNat, by omega⟩
  have ht : (t.val : ℤ) = n % 1800 := by dsimp [t]; omega
  convert cyclic p t using 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro d _
  unfold weight
  rw [ht, Int.emod_sub_emod]

noncomputable def phase (a b x : ℝ) : Phase := if x < a then .one else if x < b then .two else .three
/-- Actual finite union of half-open intervals, not a discrete cyclic predicate. -/
def tile (a b y : ℝ) : Prop :=
  (∃ d ∈ cells .one, (d : ℝ) ≤ y ∧ y < d+a) ∨
  (∃ d ∈ cells .two, (d : ℝ)+a ≤ y ∧ y < d+b) ∨
  (∃ d ∈ cells .three, (d : ℝ)+b ≤ y ∧ y < d+1)

private theorem cell_unique {k d : ℤ} {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (lo : (d : ℝ) ≤ (k : ℝ)+x) (hi : (k : ℝ)+x < (d : ℝ)+1) : d = k := by
  by_contra h
  rcases lt_or_gt_of_ne h with h|h
  · have h' : d+1 ≤ k := by omega
    have hh : (d : ℝ)+1 ≤ k := by exact_mod_cast h'
    linarith
  · have h' : k+1 ≤ d := by omega
    have hh : (k : ℝ)+1 ≤ d := by exact_mod_cast h'
    linarith

theorem tile_iff {a b x : ℝ} (ha : 0<a) (hab : a<b) (hb : b<1)
    (hx : 0 ≤ x) (hx' : x<1) (k : ℤ) :
    tile a b ((k : ℝ)+x) ↔ k ∈ cells (phase a b x) := by
  constructor
  · rintro (⟨d,hd,hl,hu⟩|⟨d,hd,hl,hu⟩|⟨d,hd,hl,hu⟩)
    all_goals have hdk : d = k := cell_unique hx hx' (by linarith) (by linarith)
    all_goals subst d
    · simpa [phase, show x < a by linarith] using hd
    · simpa [phase, show ¬x < a by linarith, show x < b by linarith] using hd
    · simpa [phase, show ¬x < a by linarith, show ¬x < b by linarith] using hd
  · unfold phase
    split_ifs with h h'
    · intro hd; exact Or.inl ⟨k, hd, by linarith, by linarith⟩
    · intro hd; exact Or.inr (Or.inl ⟨k, hd, by linarith, by linarith⟩)
    · intro hd; exact Or.inr (Or.inr ⟨k, hd, by linarith, by linarith⟩)

noncomputable def active (a b x : ℝ) (n : ℤ) := (cells (phase a b x)).map (fun d => n-d)

/-- Exactly the integer translates of the interval union containing this point. -/
theorem active_iff {a b x : ℝ} (ha : 0<a) (hab : a<b) (hb : b<1)
    (hx : 0 ≤ x) (hx' : x<1) (n m : ℤ) :
    m ∈ active a b x n ↔ tile a b ((n : ℝ)+x-(m : ℝ)) := by
  rw [show (n : ℝ)+x-(m : ℝ) = ((n-m : ℤ) : ℝ)+x by push_cast; linarith,
      tile_iff ha hab hb hx hx']
  simp only [active, List.mem_map]
  constructor
  · rintro ⟨d,hd,he⟩; rwa [show n-m = d by omega]
  · intro hd; exact ⟨n-m, hd, by omega⟩

theorem active_nodup (a b x : ℝ) (n : ℤ) : (active a b x n).Nodup := by
  apply (mask_facts (phase a b x)).1.map (fun d => n-d)
  intro i j hij h
  change n-i = n-j at h
  exact hij (by omega)

theorem exact_cover (a b x : ℝ) (n : ℤ) :
    ((active a b x n).map weight).sum = 240 := by
  simpa [active, List.map_map, Function.comp_def] using lattice_cover (phase a b x) n

/-- Remove the full anchored atom. The remaining masses are nonnegative naturals,
in common units of 1/240. -/
def complementWeight (n : ℤ) := if n = 0 then 0 else weight n

private theorem remove_anchor (L : List ℤ) (hL : L.Nodup) :
    (L.map complementWeight).sum + (if (0 : ℤ) ∈ L then 240 else 0)
      = (L.map weight).sum := by
  induction L with
  | nil => simp
  | cons m L ih =>
    obtain ⟨hm,hs⟩ := List.nodup_cons.mp hL
    specialize ih hs
    by_cases h : m = 0
    · subst m
      simp [hm] at ih
      simp [complementWeight, anchor, Nat.add_comm, ih]
    · simpa [List.mem_cons, Ne.symm h, complementWeight, h, Nat.add_assoc] using congrArg (fun v => weight m + v) ih

open Classical in
/-- Indicator of the complement at the actual real point, not just a cyclic row. -/
theorem complement_identity {a b x : ℝ} (ha : 0<a) (hab : a<b) (hb : b<1)
    (hx : 0 ≤ x) (hx' : x<1) (n : ℤ) :
    ((active a b x n).map complementWeight).sum =
      (if tile a b ((n : ℝ)+x) then 0 else 240) := by
  classical
  have h := remove_anchor _ (active_nodup a b x n)
  rw [exact_cover] at h
  have eqv := active_iff ha hab hb hx hx' n 0
  simp only [Int.cast_zero, sub_zero] at eqv
  by_cases mem : tile a b ((n : ℝ)+x)
  · simp [eqv.mpr mem, mem] at h ⊢
    exact h
  · simpa [show (0 : ℤ) ∉ active a b x n from fun h' => mem (eqv.mp h'), mem] using h

private theorem first_cells : cells .one = 0 :: (mask false).tail := by decide
private theorem third_cells : cells .three = 1800 :: (mask false).tail := by decide

/-- Ordinary integer cover equations on the first and last real phases force
period 1800. No periodicity is assumed for b. -/
theorem forced_integer_period (b : ℤ → ℕ)
    (h : ∀ (n : ℤ) (p : Phase), ((cells p).map (fun d => b (n-d))).sum = 1)
    (n : ℤ) : b (n-1800) = b n := by
  have h1 := h n .one
  have h3 := h n .three
  rw [first_cells] at h1
  rw [third_cells] at h3
  simp only [List.map_cons, List.sum_cons, sub_zero] at h1 h3
  omega

/-- Divide the even cells by two and reduce their translates modulo 900. -/
def trans (q : Bool) (t : Fin 900) : List Nat :=
  (mask q).map (fun d => (t.val + d.toNat/2) % 900)

def f (t : Nat) := t%4
def g (t : Nat) := if t%2 = 0 then 1 else 0

private theorem tile_score : ∀ t : Fin 900,
    (((trans false t).map f).sum + ((trans true t).map g).sum) % 4 = 1 := by native_decide

private theorem total_score (T : List (Fin 900)) :
    ((((T.flatMap (trans false)).map f).sum + ((T.flatMap (trans true)).map g).sum) % 4)
      = T.length % 4 := by
  induction T with
  | nil => decide
  | cons t L ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons]
    have h := tile_score t
    omega

private theorem flat_size (T : List (Fin 900)) :
    (T.flatMap (trans false)).length = T.length*30 := by
  induction T with
  | nil => rfl
  | cons t L ih =>
    have ht : (trans false t).length = 30 := by
      simp only [trans, List.length_map]; exact (mask_facts .one).2
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ht, ih]
    omega

/-- Genuine nonexistence: the same arbitrary list of centers cannot tile both
900-cycles once. Permutation equality counts multiplicities of translated hits. -/
theorem no_common_complement (T : List (Fin 900))
    (h₁ : (T.flatMap (trans false)).Perm (List.range 900))
    (h₂ : (T.flatMap (trans true)).Perm (List.range 900)) : False := by
  have size := h₁.length_eq
  rw [flat_size, List.length_range] at size
  have hs := total_score T
  rw [(h₁.map f).sum_eq, (h₂.map g).sum_eq] at hs
  have h : (((List.range 900).map f).sum + ((List.range 900).map g).sum) % 4 = 0 := by
    native_decide
  omega

#print axioms no_common_complement
#print axioms forced_integer_period
#print axioms complement_identity
#print axioms lattice_cover
#print axioms active_iff
#print axioms active_nodup
#print axioms exact_cover
end WeakInterval
