import LongCycle.Blocks
import Mathlib.Data.Finset.Powerset

noncomputable section
namespace LongCycle
open Equiv Equiv.Perm Polynomial
open scoped BigOperators

/-- Fix the actual set of labels in the distinguished cycle. -/
theorem fixed_block_sum {α : Type*} [Fintype α] [LinearOrder α] (s : Finset α) (a : α) {k : ℕ}
    (ha : a ∈ s) (hs : s.card = k) :
    (∑ σ : Perm α, if Allowed k σ ∧ orbit σ a = s then (X:ℤ[X])^exc σ else 0) =
    enum s k * enum (Outside s) k := by
  classical
  let D : Finset (Perm s × Perm (Outside s)) :=
    Finset.univ.filter fun p => Allowed k p.1 ∧ Allowed k p.2
  let T : Finset (Perm α) := Finset.univ.filter fun σ => Allowed k σ ∧ orbit σ a = s
  have eqsum : (∑ p ∈ D, (X:ℤ[X])^(exc p.1 + exc p.2)) = ∑ σ ∈ T, X^exc σ := by
    apply Finset.sum_bij (fun p _ => p.1.subtypeCongr p.2)
    · intro p hp
      have hp' : Allowed k p.1 ∧ Allowed k p.2 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(allowed_split s _ _ k).mpr hp',
        orbit_split_full s _ _ hs ha hp'.1⟩
    · intro p _ q _ hpq
      exact combine_injective s hpq
    · intro σ h
      have hh : Allowed k σ ∧ orbit σ a = s := (Finset.mem_filter.mp h).2
      have keep (x : α) : σ x ∈ s ↔ x ∈ s := by rw [←hh.2]; simp
      let l := σ.subtypePerm keep
      let r : Perm (Outside s) := σ.subtypePerm (fun x => not_congr (keep x))
      refine ⟨(l,r),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,restrict_combine s σ keep⟩
      · exact restrict_allowed σ hh.1 keep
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
      by_cases hl : Allowed k l <;> by_cases hr : Allowed k r <;> simp [hl,hr,pow_add]

/-- All eligible blocks through 0 are obtained by choosing k-1 other labels. -/
def blocks (n k : ℕ) : Finset (Finset (Fin (n+1))) :=
  ((Finset.univ.erase 0).powersetCard (k-1)).image (Insert.insert 0)

theorem mem_blocks {n k : ℕ} (hk : 0 < k) (s : Finset (Fin (n+1))) :
    s ∈ blocks n k ↔ 0 ∈ s ∧ s.card = k := by
  classical
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hb
    have h0 : 0 ∉ b := fun h => Finset.notMem_erase _ _ (hsub h)
    exact ⟨Finset.mem_insert_self ..,by rw [Finset.card_insert_of_notMem h0,hcard]; omega⟩
  · rintro ⟨h₀,hs⟩
    refine Finset.mem_image.mpr ⟨s.erase 0, Finset.mem_powersetCard.mpr ⟨?_,?_⟩,Finset.insert_erase h₀⟩
    · exact Finset.erase_subset_erase _ (Finset.subset_univ _)
    · simp [Finset.card_erase_of_mem h₀,hs]

theorem card_blocks (n k : ℕ) : (blocks n k).card = n.choose (k-1) := by
  classical
  rw [blocks, Finset.card_image_iff.mpr ?_,Finset.card_powersetCard]
  · simp
  · intro a ha b hb he
    have hn (s : Finset (Fin (n+1))) (h : s ∈ (Finset.univ.erase 0).powersetCard (k-1)) : 0 ∉ s :=
      fun h0 => Finset.notMem_erase _ _ ((Finset.mem_powersetCard.mp h).1 h0)
    simpa [Finset.erase_insert (hn a ha), Finset.erase_insert (hn b hb)] using
      congrArg (fun s : Finset (Fin (n+1)) => s.erase 0) he

theorem boundary_eq_product (n k : ℕ) (hk : 0 < k) :
    boundary n k = C ((n.choose (k-1) : ℕ) : ℤ) * E k k * E (n+1-k) k := by
  classical
  let weight (σ : Perm (Fin (n+1))) (s : Finset (Fin (n+1))) : ℤ[X] :=
    if Allowed k σ ∧ orbit σ 0 = s then X^exc σ else 0
  have decomp (σ : Perm (Fin (n+1))) :
      (if Allowed k σ ∧ (orbit σ 0).card = k then (X:ℤ[X])^exc σ else 0) =
      ∑ s ∈ blocks n k, weight σ s := by
    by_cases h : Allowed k σ
    · simp only [weight,h,true_and]
      rw [Finset.sum_ite_eq]
      have hh : orbit σ 0 ∈ blocks n k ↔ (orbit σ 0).card = k := by
        rw [mem_blocks hk]
        simp [SameCycle.refl]
      simp [hh]
    · simp [weight,h]
  have uniform (s : Finset (Fin (n+1))) (hs : s ∈ blocks n k) :
      (∑ σ,weight σ s) = E k k * E (n+1-k) k := by
    obtain ⟨h0,hcard⟩ := (mem_blocks hk s).mp hs
    rw [show (∑ σ,weight σ s) = enum s k * enum (Outside s) k from fixed_block_sum s 0 h0 hcard]
    have hl : enum s k = E k k := (enum_iso (s.orderIsoOfFin hcard) k).symm
    let t := sᶜ
    have ht : t.card = n+1-k := by simp [t,Finset.card_compl,hcard]
    let e : t ≃o Outside s := {
      toFun := fun x => ⟨x.val,Finset.mem_compl.mp x.2⟩
      invFun := fun x => ⟨x.val,Finset.mem_compl.mpr x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
    have hr : enum (Outside s) k = E (n+1-k) k := (enum_iso ((t.orderIsoOfFin ht).trans e) k).symm
    rw [hl,hr]
  unfold boundary
  simp_rw [decomp]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl uniform,Finset.sum_const,card_blocks,nsmul_eq_mul]
  simp only [Polynomial.C_eq_natCast]
  ring

/-- The permutation-to-polynomial recurrence, with the boundary single-cycle
factor E(k,k) and the empty permutation included in the lagged term. -/
theorem insertion_recurrence (n k : ℕ) (hk : 2 ≤ k) :
    E (n+1) k = C (n:ℤ)*X*E n k + X*(1-X)*(E n k).derivative +
      C ((n.choose (k-1):ℕ):ℤ)*E k k*E (n+1-k) k := by
  rw [split_row, ordinary_eq_derivative n k hk, boundary_eq_product n k (by omega)]

end LongCycle
