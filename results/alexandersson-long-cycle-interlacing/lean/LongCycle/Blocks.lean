import LongCycle.InsertedPolynomial
import Mathlib.Data.Finset.Sort

noncomputable section
open Equiv Equiv.Perm Polynomial
open scoped BigOperators

namespace LongCycle

def enum (α : Type*) [Fintype α] [LinearOrder α] (k : ℕ) : ℤ[X] :=
  ∑ σ : Perm α, if Allowed k σ then X^exc σ else 0

theorem enum_iso {α β : Type*} [Fintype α] [Fintype β] [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) (k : ℕ) : enum α k = enum β k := by
  classical
  have pow_e (σ : Perm α) (d : ℕ) (i : α) :
      (e.toEquiv.permCongr σ ^ d) (e i) = e ((σ ^ d) i) := by
    induction d with
    | zero => simp
    | succ d ih => simp [pow_succ',mul_apply,ih]
  have ha (σ : Perm α) : Allowed k (e.toEquiv.permCongr σ) ↔ Allowed k σ := by
    constructor
    · intro h i d hd eq
      exact h (e i) d hd (by rw [pow_e,eq])
    · intro h j d hd eq
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [pow_e] at eq
      exact h i d hd (e.injective eq)
  have he (σ : Perm α) : exc (e.toEquiv.permCongr σ) = exc σ := by
    unfold exc
    rw [← Equiv.sum_comp e.toEquiv]
    simp
  apply Fintype.sum_equiv e.toEquiv.permCongr
  intro σ
  simp only [ha,he]

section Split
variable {α : Type*} [Fintype α] [LinearOrder α]
variable (s : Finset α)
abbrev Outside (s : Finset α) := {x : α // x ∉ s}

omit [Fintype α] in
theorem split_pow_left (l : Perm s) (r : Perm (Outside s)) (x : s) (d : ℕ) :
    (l.subtypeCongr r ^ d) x.val = ((l^d) x).val := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pow_succ',pow_succ',mul_apply,mul_apply,ih,Perm.subtypeCongr.left_apply]

omit [Fintype α] in
theorem split_pow_right (l : Perm s) (r : Perm (Outside s)) (x : Outside s) (d : ℕ) :
    (l.subtypeCongr r ^ d) x.val = ((r^d) x).val := by
  induction d with
  | zero => rfl
  | succ d ih => rw [pow_succ',pow_succ',mul_apply,mul_apply,ih,Perm.subtypeCongr.right_apply]

omit [Fintype α] in
theorem allowed_split (l : Perm s) (r : Perm (Outside s)) (k : ℕ) :
    Allowed k (l.subtypeCongr r) ↔ Allowed k l ∧ Allowed k r := by
  constructor
  · intro h
    constructor
    · intro x d hd eq
      exact h x.val d hd (by rw [split_pow_left,eq])
    · intro x d hd eq
      exact h x.val d hd (by rw [split_pow_right,eq])
  · rintro ⟨hl,hr⟩ x d hd eq
    by_cases hx : x ∈ s
    · exact hl ⟨x,hx⟩ d hd (Subtype.ext ((split_pow_left s l r ⟨x,hx⟩ d).symm.trans eq))
    · exact hr ⟨x,hx⟩ d hd (Subtype.ext ((split_pow_right s l r ⟨x,hx⟩ d).symm.trans eq))

theorem exc_split (l : Perm s) (r : Perm (Outside s)) :
    exc (l.subtypeCongr r) = exc l + exc r := by
  rw [exc,← Fintype.sum_subtype_add_sum_subtype (fun x => x ∈ s)]
  congr 1
  · unfold exc
    apply Finset.sum_congr
    · ext x; simp
    intro x _
    rw [Perm.subtypeCongr.left_apply _ _ x.2]
    rfl
  · unfold exc
    apply Finset.sum_congr
    · ext x; simp
    intro x _
    rw [Perm.subtypeCongr.right_apply _ _ x.2]
    rfl

theorem orbit_split_full (l : Perm s) (r : Perm (Outside s)) {k : ℕ} {a : α}
    (hs : s.card = k) (ha : a ∈ s) (hl : Allowed k l) : orbit (l.subtypeCongr r) a = s := by
  have hfull : orbit l ⟨a,ha⟩ = Finset.univ := by
    apply Finset.eq_univ_of_card
    have h := (allowed_iff_orbit l).mp hl ⟨a,ha⟩
    have hu := (orbit l ⟨a,ha⟩).card_le_univ
    simpa [hs] using (le_antisymm hu (by simpa [hs] using h))
  ext b
  rw [mem_orbit]
  constructor
  · intro h
    obtain ⟨d,_,eq⟩ := h.exists_pow_eq'
    have hx := (split_pow_left s l r ⟨a,ha⟩ d).symm.trans eq
    rw [←hx]
    exact ((l^d) ⟨a,ha⟩).2
  · intro hb
    have hh : l.SameCycle ⟨a,ha⟩ ⟨b,hb⟩ := mem_orbit.mp (by rw [hfull]; simp)
    obtain ⟨d,_,eq⟩ := hh.exists_pow_eq'
    exact ⟨(d:ℤ), by rw [zpow_natCast]; exact (split_pow_left s l r ⟨a,ha⟩ d).trans (congrArg Subtype.val eq)⟩

omit [Fintype α] [LinearOrder α] in
theorem restrict_allowed (σ : Perm α) {k : ℕ} (h : Allowed k σ) {p : α → Prop}
    (hh : ∀ x, p (σ x) ↔ p x) : Allowed k (σ.subtypePerm hh) := by
  intro i d hd eq
  rw [Perm.subtypePerm_pow] at eq
  exact h i.val d hd (congrArg Subtype.val eq)

omit [Fintype α] in
theorem restrict_combine (σ : Perm α) (hs : ∀ x, σ x ∈ s ↔ x ∈ s) :
    (σ.subtypePerm hs).subtypeCongr (σ.subtypePerm (fun x => not_congr (hs x))) = σ := by
  apply Equiv.ext
  intro x
  by_cases hx : x ∈ s
  · simp [Perm.subtypeCongr.left_apply _ _ hx]
  · simp [Perm.subtypeCongr.right_apply _ _ hx]

omit [Fintype α] in
theorem combine_injective : Function.Injective
    (fun p : Perm s × Perm (Outside s) => p.1.subtypeCongr p.2) := by
  intro p q h
  apply Prod.ext
  · apply Equiv.ext
    intro x
    apply Subtype.ext
    simpa [Perm.subtypeCongr.left_apply _ _ x.2] using congrArg (fun σ : Perm α => σ x.val) h
  · apply Equiv.ext
    intro x
    apply Subtype.ext
    simpa [Perm.subtypeCongr.right_apply _ _ x.2] using congrArg (fun σ : Perm α => σ x.val) h

end Split
end LongCycle
