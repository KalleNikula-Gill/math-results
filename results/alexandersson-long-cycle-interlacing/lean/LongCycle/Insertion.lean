import LongCycle.Extrema

namespace LongCycle
open Equiv Equiv.Perm Function
open scoped BigOperators

/-- This orbit includes the label itself, even at a fixed point. -/
noncomputable def orbit {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (a : α) : Finset α :=
  Finset.univ.filter (σ.SameCycle a)

@[simp] theorem mem_orbit {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α} {a b : α} :
    b ∈ orbit σ a ↔ σ.SameCycle a b := by simp [orbit]

theorem orbit_isCycleOn {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (a : α) : σ.IsCycleOn (orbit σ a) := by
  refine ⟨⟨?_,σ.injective.injOn,?_⟩,?_⟩
  · intro x hx
    exact mem_orbit.mpr ((mem_orbit.mp hx).apply_right)
  · intro x hx
    refine ⟨σ⁻¹ x,mem_orbit.mpr ((mem_orbit.mp hx).inv_apply_right),σ.apply_inv_self x⟩
  · intro x hx y hy
    exact (mem_orbit.mp hx).symm.trans (mem_orbit.mp hy)

theorem allowed_iff_orbit {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (σ : Perm α) :
    Allowed k σ ↔ ∀ i, k ≤ (orbit σ i).card := by
  have hi (i : α) : i ∈ orbit σ i := mem_orbit.mpr (SameCycle.refl _ _)
  constructor
  · intro h i
    by_contra! hs
    exact h i ⟨_,hs⟩ (Finset.card_pos.mpr ⟨i,hi i⟩)
      (((orbit_isCycleOn σ i).pow_apply_eq (hi i)).mpr dvd_rfl)
  · intro h i d hd he
    have hv := Nat.le_of_dvd hd (((orbit_isCycleOn σ i).pow_apply_eq (hi i)).mp he)
    exact (Nat.not_lt_of_ge ((h i).trans hv)) d.isLt

theorem maps_cycle {α β : Type*} [Finite α] (σ : Perm α) (τ : Perm β) (f : α → β)
    (edge : ∀ i, τ.SameCycle (f i) (f (σ i))) {a b : α} (h : σ.SameCycle a b) :
    τ.SameCycle (f a) (f b) := by
  obtain ⟨d,hd,rfl⟩ := h.exists_pow_eq'
  clear hd h
  induction d with
  | zero => exact SameCycle.rfl
  | succ d ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (edge _)

private theorem insert_edge {n : ℕ} (σ : Perm (Fin n)) (a i : Fin n) (h : i ≠ a) :
    insertAfter σ a i.succ = (σ i).succ := by
  simp [insertAfter,Equiv.swap_apply_def,σ.injective.ne h]

theorem sameCycle_insert {n : ℕ} (σ : Perm (Fin n)) (a i j : Fin n) :
    (insertAfter σ a).SameCycle i.succ j.succ ↔ σ.SameCycle i j := by
  let τ := insertAfter σ a
  let π : Fin (n+1) → Fin n := Fin.cases a id
  have hrel (b : Fin (n+1)) : σ.SameCycle (π b) (π (τ b)) := by
    refine Fin.cases ?_ (fun u => ?_) b
    · simpa [π,τ,insertAfter] using (SameCycle.rfl (f:=σ) (x:=a)).apply_right
    · by_cases h : u = a
      · subst u
        simp [π,τ,insertAfter,SameCycle.rfl]
      · rw [show τ u.succ = (σ u).succ from insert_edge σ a u h]
        exact (SameCycle.rfl (f:=σ) (x:=u)).apply_right
  have hedge (u : Fin n) : τ.SameCycle u.succ (σ u).succ := by
    by_cases h : u = a
    · subst u
      have h₁ : τ a.succ = 0 := by simp [τ,insertAfter]
      have h₂ : τ 0 = (σ a).succ := by simp [τ,insertAfter]
      rw [← h₂, ← h₁]
      exact (SameCycle.rfl (f:=τ) (x:=a.succ)).apply_right.apply_right
    · rw [← insert_edge σ a u h]
      exact (SameCycle.rfl (f:=τ) (x:=u.succ)).apply_right
  exact ⟨fun h => maps_cycle τ σ π hrel h, fun h => maps_cycle σ τ Fin.succ hedge h⟩

theorem orbit_insert_succ {n : ℕ} (σ : Perm (Fin n)) (a i : Fin n) :
    (orbit (insertAfter σ a) i.succ).card =
    (if σ.SameCycle i a then 1 else 0) + (orbit σ i).card := by
  have he : insertAfter σ a a.succ = 0 := by simp [insertAfter]
  have hz : (insertAfter σ a).SameCycle i.succ 0 ↔ σ.SameCycle i a := by
    rw [← he, sameCycle_apply_right, sameCycle_insert]
  simp [orbit, Fin.card_filter_univ_succ', hz, sameCycle_insert]

theorem orbit_eq_of_same {n : ℕ} {σ : Perm (Fin n)} {i a : Fin n} (h : σ.SameCycle i a) :
    orbit σ i = orbit σ a := by
  ext b
  exact mem_orbit.trans ((show σ.SameCycle i b ↔ σ.SameCycle a b from
    ⟨fun t => h.symm.trans t, fun t => h.trans t⟩).trans mem_orbit.symm)

theorem orbit_insert_zero {n : ℕ} (σ : Perm (Fin n)) (a : Fin n) :
    (orbit (insertAfter σ a) 0).card = (orbit σ a).card + 1 := by
  have ha : (insertAfter σ a).SameCycle a.succ 0 := by
    simpa [insertAfter] using (SameCycle.rfl (f:=insertAfter σ a) (x:=a.succ)).apply_right
  rw [← orbit_eq_of_same ha, orbit_insert_succ, if_pos (SameCycle.refl _ _), Nat.add_comm]

/-- Removing the inserted letter preserves admissibility precisely in the
part where the distinguished new cycle is longer than k. -/
theorem ordinary_insertion_iff {n k : ℕ} (σ : Perm (Fin n)) (a : Fin n) :
    (Allowed k (insertAfter σ a) ∧ k < (orbit (insertAfter σ a) 0).card) ↔ Allowed k σ := by
  rw [allowed_iff_orbit,allowed_iff_orbit,orbit_insert_zero]
  constructor
  · intro ⟨h,ha⟩ i
    by_cases hs : σ.SameCycle i a
    · rw [orbit_eq_of_same hs]
      omega
    · simpa [orbit_insert_succ,hs] using h i.succ
  · intro h
    refine ⟨?_,by have := h a; omega⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [orbit_insert_zero]
      exact (h a).trans (Nat.le_succ _)
    · rw [orbit_insert_succ]
      exact (h j).trans (Nat.le_add_left _ _)

end LongCycle
