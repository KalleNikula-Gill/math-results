import LongCycle.Recurrence

noncomputable section
namespace LongCycle
open Equiv Equiv.Perm Polynomial
open scoped BigOperators

theorem allowed_weaken {α : Type*} (σ : Perm α) {k j : ℕ} (h : k ≤ j) (ha : Allowed j σ) :
    Allowed k σ := fun x d hd => ha x ⟨d.val,d.isLt.trans_le h⟩ hd

theorem restriction_full_cycle {α : Type*} [Fintype α] [LinearOrder α] (σ : Perm α)
    (s : Finset α) (a : α) (ha : a ∈ s) (he : orbit σ a = s)
    (keep : ∀ x, σ x ∈ s ↔ x ∈ s) : Allowed s.card (σ.subtypePerm keep) := by
  let l := σ.subtypePerm keep
  have connected (b : s) : l.SameCycle ⟨a,ha⟩ b := by
    have hb : σ.SameCycle a b.val := mem_orbit.mp (he ▸ b.2)
    obtain ⟨d,_,eq⟩ := hb.exists_pow_eq'
    refine ⟨(d:ℤ),?_⟩
    rw [zpow_natCast]
    apply Subtype.ext
    change ((σ.subtypePerm keep ^ d) ⟨a,ha⟩).val = b.val
    rw [Perm.subtypePerm_pow]
    exact eq
  apply (allowed_iff_orbit l).mpr
  intro x
  have h : orbit l x = Finset.univ := Finset.eq_univ_of_forall fun y =>
    mem_orbit.mpr ((connected x).symm.trans (connected y))
  simp [h]

theorem fixed_length_sum {α : Type*} [Fintype α] [LinearOrder α] (s : Finset α) (a : α) {k j : ℕ} (hkj : k ≤ j)
    (ha : a ∈ s) (hs : s.card = j) :
    (∑ σ : Perm α, if Allowed k σ ∧ orbit σ a = s then (X:ℤ[X])^exc σ else 0) =
    enum s j * enum (Outside s) k := by
  classical
  let D : Finset (Perm s × Perm (Outside s)) :=
    Finset.univ.filter fun p => Allowed j p.1 ∧ Allowed k p.2
  let T : Finset (Perm α) := Finset.univ.filter fun σ => Allowed k σ ∧ orbit σ a = s
  have eqsum : (∑ p ∈ D, (X:ℤ[X])^(exc p.1 + exc p.2)) = ∑ σ ∈ T, X^exc σ := by
    apply Finset.sum_bij (fun p _ => p.1.subtypeCongr p.2)
    · intro p hp
      have hp' : Allowed j p.1 ∧ Allowed k p.2 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(allowed_split s _ _ k).mpr ⟨allowed_weaken p.1 hkj hp'.1,hp'.2⟩,
        orbit_split_full s _ _ hs ha hp'.1⟩
    · intro p _ q _ hpq
      exact combine_injective s hpq
    · intro σ h
      have hh : Allowed k σ ∧ orbit σ a = s := (Finset.mem_filter.mp h).2
      have keep (x : α) : σ x ∈ s ↔ x ∈ s := by rw [←hh.2]; simp
      let l := σ.subtypePerm keep
      let r : Perm (Outside s) := σ.subtypePerm (fun x => not_congr (keep x))
      refine ⟨(l,r),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,restrict_combine s σ keep⟩
      · rw [← hs]
        exact restriction_full_cycle σ s a ha hh.2 keep
      · exact restrict_allowed σ hh.1 (fun x => not_congr (keep x))
    · intro p _
      rw [exc_split]
  calc
    _ = ∑ σ ∈ T, X^exc σ := by simp only [T,Finset.sum_filter]
    _ = ∑ p ∈ D, X^(exc p.1 + exc p.2) := eqsum.symm
    _ = _ := by
      simp only [D,Finset.sum_filter,Fintype.sum_prod_type,enum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hl : Allowed j l <;> by_cases hr : Allowed k r <;> simp [hl,hr,pow_add]

theorem exact_length_sum (n k j : ℕ) (hkj : k ≤ j) (hj : 0 < j) :
    (∑ σ : Perm (Fin (n+1)), if Allowed k σ ∧ (orbit σ 0).card = j then (X:ℤ[X])^exc σ else 0) = C ((n.choose (j-1) : ℕ) : ℤ) * E j j * E (n+1-j) k := by
  classical
  let weight (σ : Perm (Fin (n+1))) (s : Finset (Fin (n+1))) : ℤ[X] :=
    if Allowed k σ ∧ orbit σ 0 = s then X^exc σ else 0
  have decomp (σ : Perm (Fin (n+1))) :
      (if Allowed k σ ∧ (orbit σ 0).card = j then (X:ℤ[X])^exc σ else 0) =
      ∑ s ∈ blocks n j, weight σ s := by
    by_cases h : Allowed k σ
    · simp only [weight,h,true_and]
      rw [Finset.sum_ite_eq]
      have hh : orbit σ 0 ∈ blocks n j ↔ (orbit σ 0).card = j := by
        rw [mem_blocks hj]
        simp [SameCycle.refl]
      simp [hh]
    · simp [weight,h]
  have uniform (s : Finset (Fin (n+1))) (hs : s ∈ blocks n j) :
      (∑ σ,weight σ s) = E j j * E (n+1-j) k := by
    obtain ⟨h0,hcard⟩ := (mem_blocks hj s).mp hs
    rw [show (∑ σ,weight σ s) = enum s j * enum (Outside s) k from fixed_length_sum s 0 hkj h0 hcard]
    have hl : enum s j = E j j := (enum_iso (s.orderIsoOfFin hcard) j).symm
    let t := sᶜ
    have ht : t.card = n+1-j := by simp [t,Finset.card_compl,hcard]
    let e : t ≃o Outside s := {
      toFun := fun x => ⟨x.val,Finset.mem_compl.mp x.2⟩
      invFun := fun x => ⟨x.val,Finset.mem_compl.mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
    have hr : enum (Outside s) k = E (n+1-j) k := (enum_iso ((t.orderIsoOfFin ht).trans e) k).symm
    rw [hl,hr]
  simp_rw [decomp]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl uniform,Finset.sum_const,card_blocks,nsmul_eq_mul]
  simp only [Polynomial.C_eq_natCast]
  ring


/-- Distinguishing the cycle of the smallest label gives the labelled assembly
recurrence, including exactly one choice of the empty complement. -/
theorem distinguished_cycle_recurrence (n k : ℕ) (hk : 2 ≤ k) :
    E (n+1) k = ∑ j ∈ (Finset.range (n+2)).filter (k ≤ ·),
      C ((n.choose (j-1):ℕ):ℤ)*E j j*E (n+1-j) k := by
  classical
  let term (σ : Perm (Fin (n+1))) (j : ℕ) : ℤ[X] :=
    if Allowed k σ ∧ (orbit σ 0).card = j then X^exc σ else 0
  have hsplit (σ : Perm (Fin (n+1))) :
      (if Allowed k σ then (X:ℤ[X])^exc σ else 0) =
        ∑ j ∈ (Finset.range (n+2)).filter (k ≤ ·), term σ j := by
    by_cases h : Allowed k σ
    · have lo := (allowed_iff_orbit σ).mp h 0
      have hi := (orbit σ 0).card_le_univ
      simp only [Fintype.card_fin] at hi
      simp [term,h,Finset.sum_ite_eq,Finset.mem_range,lo,show (orbit σ 0).card < n+2 by omega]
    · simp [term,h]
  change (∑ σ : Perm (Fin (n+1)), if Allowed k σ then (X:ℤ[X])^exc σ else 0) = _
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  exact exact_length_sum n k j (Finset.mem_filter.mp hj).2 (by have := (Finset.mem_filter.mp hj).2; omega)

end LongCycle
