import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Tauto

namespace AlikhaniPeng
-- Directed adjacency suffices; for ordinary graphs use the symmetric edge relation.
structure Rooted (V : Type) where
  root : V
  adj : V → V → Prop

def join (g : Rooted V) (h : Rooted W) : Rooted (V ⊕ W) where
  root := .inl g.root
  adj
    | .inl u, .inl v => g.adj u v
    | .inr u, .inr v => h.adj u v
    | .inl u, .inr v => u = g.root ∧ v = h.root
    | .inr u, .inl v => u = h.root ∧ v = g.root

def Dom (g : Rooted V) (s : V → Bool) (v : V) : Prop :=
  s v = true ∨ ∃ w, g.adj v w ∧ s w = true

def Good (g : Rooted V) (s : V → Bool) : Prop := ∀ v, v ≠ g.root → Dom g s v

inductive State | picked | covered | needs | invalid deriving DecidableEq

noncomputable def state (g : Rooted V) (s : V → Bool) : State := by
  classical
  exact if Good g s then
    if s g.root then .picked else if Dom g s g.root then .covered else .needs
  else .invalid

def trans : State → State → State
  | .invalid, _ | _, .invalid => .invalid
  | .picked, _ => .picked
  | _, .needs => .invalid
  | _, .picked => .covered
  | a, .covered => a

theorem dom_left (g : Rooted V) (h : Rooted W) (s : V → Bool) (t : W → Bool) (u : V) :
    Dom (join g h) (Sum.elim s t) (.inl u) ↔ Dom g s u ∨ (u = g.root ∧ t h.root = true) := by
  simp [Dom, Sum.exists, join]
  aesop

theorem dom_right (g : Rooted V) (h : Rooted W) (s : V → Bool) (t : W → Bool) (u : W) :
    Dom (join g h) (Sum.elim s t) (.inr u) ↔ Dom h t u ∨ (u = h.root ∧ s g.root = true) := by
  simp [Dom, Sum.exists, join]
  aesop

theorem good_join (g : Rooted V) (h : Rooted W) (s : V → Bool) (t : W → Bool) :
    Good (join g h) (Sum.elim s t) ↔ Good g s ∧ Good h t ∧
      (Dom h t h.root ∨ s g.root = true) := by
  constructor
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · intro u hu
      simpa [dom_left, hu] using H (.inl u) (by simpa [join] using hu)
    · intro u hu
      simpa [dom_right, hu] using H (.inr u) (by simp [join])
    · simpa [dom_right] using H (.inr h.root) (by simp [join])
  · rintro ⟨Hg,Hh,H⟩ (u|u) hu
    · exact (dom_left ..).2 (.inl (Hg u (by simpa [join] using hu)))
    · apply (dom_right ..).2
      by_cases eq : u = h.root
      · simpa [eq] using H
      · exact .inl (Hh u eq)

theorem state_join (g : Rooted V) (h : Rooted W) (s : V → Bool) (t : W → Bool) :
    state (join g h) (Sum.elim s t) = trans (state g s) (state h t) := by
  classical
  have A : s g.root = true → Dom g s g.root := Or.inl
  have B : t h.root = true → Dom h t h.root := Or.inl
  simp only [state, good_join, show (join g h).root = Sum.inl g.root from rfl,
    dom_left, Sum.elim_inl, true_and, eq_self]
  by_cases ga : Good g s <;> by_cases gb : Good h t <;>
    by_cases sa : s g.root = true <;> by_cases sb : t h.root = true <;>
    by_cases da : Dom g s g.root <;> by_cases db : Dom h t h.root <;>
    simp_all [trans]

theorem dominates_iff (g : Rooted V) (s : V → Bool) :
    (∀ v, Dom g s v) ↔ (state g s = .picked ∨ state g s = .covered) := by
  classical
  have A : s g.root = true → Dom g s g.root := Or.inl
  have B : (∀ v, Dom g s v) ↔ Good g s ∧ Dom g s g.root := by
    constructor
    · exact fun h => ⟨fun v _ => h v, h _⟩
    · rintro ⟨h,r⟩ v
      by_cases eq : v = g.root
      · simpa [eq] using r
      · exact h v eq
  rw [B]
  by_cases ga : Good g s <;> by_cases sa : s g.root = true <;>
    by_cases da : Dom g s g.root <;> simp_all [state]

#print axioms state_join
#print axioms dominates_iff

variable {R : Type} [CommSemiring R]

-- x=X in ℕ[X] gives the usual polynomial; no polynomial operations are axiomatized.
def weight [Fintype V] (x : R) (s : V → Bool) : R := ∏ v, if s v then x else 1

theorem weight_join [Fintype V] [Fintype W] (x : R) (s : V → Bool) (t : W → Bool) :
    weight x (Sum.elim s t) = weight x s * weight x t := by
  simp [weight, Fintype.prod_sum_type]

noncomputable def tally [Fintype V] (g : Rooted V) (x : R) (k : State) : R := by
  classical
  exact ∑ s : V → Bool, if state g s = k then weight x s else 0

open scoped Classical in
private theorem tally_join [Fintype V] [Fintype W] (g : Rooted V) (h : Rooted W)
    (x : R) (k : State) :
    tally (join g h) x k = ∑ s : V → Bool, ∑ t : W → Bool,
      if trans (state g s) (state h t) = k then weight x s * weight x t else 0 := by
  classical
  unfold tally
  trans ∑ p : (V → Bool) × (W → Bool),
    if trans (state g p.1) (state h p.2) = k then weight x p.1 * weight x p.2 else 0
  · letI : DecidableEq (V ⊕ W) := Classical.decEq _
    apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W Bool)
    intro a
    obtain ⟨⟨s,t⟩,rfl⟩ := (Equiv.sumArrowEquivProdArrow V W Bool).symm.surjective a
    simp only [Equiv.apply_symm_apply]
    change (if state (join g h) (Sum.elim s t) = k then weight x (Sum.elim s t) else 0) = _
    rw [state_join, weight_join]
  · rw [Fintype.sum_prod_type]

-- Every assignment on the glued graph has a unique pair of restrictions.
-- A,B,C are selected root, unselected but dominated root, and root needs parent.
theorem recurrence [Fintype V] [Fintype W] (g : Rooted V) (h : Rooted W) (x : R) :
    let L := tally g x
    let H := tally h x
    let J := tally (join g h) x
    J .picked = L .picked * (H .picked + H .covered + H .needs) ∧
    J .covered = L .covered * (H .picked + H .covered) + L .needs * H .picked ∧
    J .needs = L .needs * H .covered := by
  classical
  dsimp only
  simp only [tally_join]
  simp only [tally, Finset.sum_add_distrib.symm, Finset.sum_mul, Finset.mul_sum]
  constructor
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro s _
    cases state g s <;> cases state h t <;> simp [trans]
  constructor <;> rw [Finset.sum_comm] <;>
    apply Finset.sum_congr rfl <;> intro t _ <;>
    apply Finset.sum_congr rfl <;> intro s _ <;>
    cases state g s <;> cases state h t <;> simp [trans]

noncomputable def domination [Fintype V] (g : Rooted V) (x : R) : R := by
  classical
  exact ∑ s : V → Bool, if ∀ v, Dom g s v then weight x s else 0

theorem domination_tally [Fintype V] (g : Rooted V) (x : R) :
    domination g x = tally g x .picked + tally g x .covered := by
  classical
  simp only [domination, tally, ← Finset.sum_add_distrib, dominates_iff]
  apply Finset.sum_congr rfl
  intro s _
  cases state g s <;> simp

def atom : Rooted Unit := ⟨(), fun _ _ => False⟩

theorem atom_tally (x : R) :
    tally atom x .picked = x ∧ tally atom x .covered = 0 ∧ tally atom x .needs = 1 := by
  classical
  have base (k : State) : tally atom x k =
      (if State.picked = k then x else 0) + (if State.needs = k then 1 else 0) := by
    unfold tally
    trans ∑ b : Bool, if state atom (fun _ => b) = k then weight x (fun _ : Unit => b) else 0
    · letI : DecidableEq Unit := Classical.decEq _
      apply Fintype.sum_equiv (Equiv.funUnique Unit Bool)
      intro f
      have hf : (fun _ : Unit => (Equiv.funUnique Unit Bool) f) = f := by
        funext u
        cases u
        rfl
      rw [hf]
    · rw [Fintype.sum_bool]
      simp [state, Good, Dom, atom, weight]
  simp [base]

#print axioms atom_tally
#print axioms recurrence
#print axioms domination_tally

-- K_{1,n}: n successive attachments to the retained centre.
def StarV : ℕ → Type
  | 0 => Unit
  | n+1 => StarV n ⊕ Unit

instance starFintype : (n : ℕ) → Fintype (StarV n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 =>
    letI := starFintype n
    inferInstanceAs (Fintype (StarV n ⊕ Unit))

def star : (n : ℕ) → Rooted (StarV n)
  | 0 => atom
  | n+1 => join (star n) atom

theorem star_tallies (n : ℕ) (x : R) :
    tally (star n) x .picked = x * (x+1)^n ∧
    tally (star n) x .covered + tally (star n) x .needs = x^n := by
  obtain ⟨ha,hb,hc⟩ := atom_tally x
  induction n with
  | zero => simp [star, ha,hb,hc]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := recurrence (star n) atom x
    change tally (join (star n) atom) x .picked = _ ∧
      tally (join (star n) atom) x .covered + tally (join (star n) atom) x .needs = _
    rw [a,b,c,ha,hb,hc,ih.1]
    simp [pow_succ, mul_assoc, ← add_mul, ih.2]

theorem star_domination (n : ℕ) (x : R) :
    domination (star (n+1)) x = x * (x+1)^(n+1) + x^(n+1) := by
  obtain ⟨a,b⟩ := star_tallies (n+1) x
  have c := (recurrence (star n) atom x).2.2
  rw [(atom_tally x).2.1, mul_zero] at c
  change tally (star (n+1)) x .needs = 0 at c
  rw [c, add_zero] at b
  rw [domination_tally,a,b]

#print axioms star_domination

open Polynomial

def sc (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => n.choose k + if k+1 = n then 1 else 0

theorem star_coeff (n k : ℕ) : (domination (star (n+1)) (X : ℕ[X])).coeff k = sc (n+1) k := by
  rw [star_domination, coeff_add]
  cases k with
  | zero => simp [sc, coeff_X_pow]
  | succ k => simp [sc, coeff_X_mul, coeff_X_add_one_pow, coeff_X_pow]

def Unimodal (a : ℕ → ℕ) : Prop := ∃ m, (∀ k < m, a k ≤ a (k+1)) ∧
  ∀ k, m ≤ k → a (k+1) ≤ a k

private theorem choose_fall (n k : ℕ) (h : n/2 ≤ k) : n.choose (k+1) ≤ n.choose k := by
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k+1)
  rw [Nat.choose_succ_right_eq]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem end_bump (n : ℕ) (hn : 4 ≤ n) :
    n.choose (n-1) + 1 ≤ n.choose (n-2) := by
  rw [Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_symm (by omega : 2 ≤ n),
    Nat.choose_one_right, Nat.choose_two_right]
  have h := Nat.mul_le_mul_left n (by omega : 3 ≤ n-1)
  omega

private theorem large_sc (n : ℕ) (hn : 4 ≤ n) : Unimodal (sc n) := by
  refine ⟨n/2+1, ?_, ?_⟩
  · intro k hk
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      have h := Nat.choose_le_succ_of_lt_half_left (n := n) (r := k) (by omega)
      simp only [sc, if_neg (by omega : k+1 ≠ n), Nat.add_zero]
      omega
  · intro k hk
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    by_cases hb : k+1+1 = n
    · have h := end_bump n hn
      have h1 : n-1 = k+1 := by omega
      have h2 : n-2 = k := by omega
      simpa [sc,hb,show k+1 ≠ n by omega,h1,h2] using h
    · have h := choose_fall n k (by omega)
      simp only [sc, if_neg hb, Nat.add_zero]
      omega

theorem star_unimodal_large (n : ℕ) (h : 4 ≤ n+1) :
    Unimodal (fun k => (domination (star (n+1)) (X : ℕ[X])).coeff k) := by
  simp only [star_coeff]
  exact large_sc _ h

#print axioms star_unimodal_large

private theorem sc_tail {n k : ℕ} (h : n+1 < k) : sc n k = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    simp [sc,Nat.choose_eq_zero_of_lt (by omega : n < k),show k+1 ≠ n by omega]

private theorem small_sc (n : ℕ) (h : n < 4) : Unimodal (sc n) := by
  have check : ∀ a : Fin 4, ∀ i : Fin 6,
      (i.val < max 1 a.val → sc a i ≤ sc a (i.val+1)) ∧
      (max 1 a.val ≤ i.val → sc a (i.val+1) ≤ sc a i) := by decide
  refine ⟨max 1 n, ?_, ?_⟩
  · intro k hk
    exact (check ⟨n,h⟩ ⟨k,by omega⟩).1 hk
  · intro k hk
    by_cases hs : k < 6
    · exact (check ⟨n,h⟩ ⟨k,hs⟩).2 hk
    · rw [sc_tail (by omega : n+1 < k+1)]
      exact Nat.zero_le _

theorem star_unimodal (n : ℕ) :
    Unimodal (fun k => (domination (star n) (X : ℕ[X])).coeff k) := by
  cases n with
  | zero =>
    have b := atom_tally (X : ℕ[X])
    have e : domination (star 0) (X : ℕ[X]) = X := by
      rw [domination_tally]
      change tally atom _ .picked + tally atom _ .covered = _
      rw [b.1, b.2.1, add_zero]
    rw [e]
    have cf (k : ℕ) : (X : ℕ[X]).coeff k = sc 0 k := by
      cases k with
      | zero => simp [sc]
      | succ k =>
        cases k <;> simp [sc,coeff_X]
    simp only [cf]
    exact small_sc 0 (by decide)
  | succ n =>
    simp only [star_coeff]
    by_cases h : 4 ≤ n+1
    · exact large_sc _ h
    · exact small_sc _ (by omega)
#print axioms star_unimodal

end AlikhaniPeng
