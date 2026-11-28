import LongCycle.Counts
import Mathlib.Dynamics.PeriodicPts.Lemmas

namespace LongCycle
open Equiv Function Polynomial Fin.NatCast
open scoped BigOperators

theorem allowed_iff_cycle_length {n k : ℕ} (σ : Perm (Fin n)) :
    Allowed k σ ↔ ∀ i, k ≤ minimalPeriod (σ : Fin n → Fin n) i := by
  constructor
  · intro h i
    by_contra! hshort
    let t := minimalPeriod (σ : Fin n → Fin n) i
    have ht : 0 < t := minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts i)
    exact h i ⟨t,hshort⟩ ht (isPeriodicPt_minimalPeriod _ _)
  · intro h i d hd he
    have hp : IsPeriodicPt (σ : Fin n → Fin n) d.val i := he
    have := hp.minimalPeriod_le hd
    exact (Nat.not_lt_of_ge ((h i).trans this)) d.isLt

theorem rotate_allowed {n k : ℕ} (hkn : k ≤ n+1) : Allowed k (finRotate (n+1)) := by
  have hp (d : ℕ) (i : Fin (n+1)) : (finRotate (n+1) ^ d) i = i + (d : Fin (n+1)) := by
    induction d with
    | zero => simp
    | succ d ih => simp [pow_succ', Equiv.Perm.mul_apply, ih, add_assoc]
  intro i d hd he
  rw [hp] at he
  have hz : (d.val : Fin (n+1)) = 0 := add_left_cancel (he.trans (add_zero i).symm)
  have hv := congrArg Fin.val hz
  simp only [Fin.val_natCast, Fin.val_zero, Nat.mod_eq_of_lt (d.isLt.trans_le hkn)] at hv
  omega

theorem cycle_has_excedance {n k : ℕ} (hk : 2 ≤ k) {σ : Perm (Fin (n+1))}
    (ha : Allowed k σ) : 0 < exc σ := by
  have hz : 0 < σ 0 := Fin.pos_iff_ne_zero.mpr (no_fixed hk ha 0)
  rw [exc, Fin.sum_univ_succ, if_pos hz]
  omega

theorem allowed_one_exc_unique {n k : ℕ} (hk : 2 ≤ k) {σ : Perm (Fin (n+1))}
    (ha : Allowed k σ) (he : exc σ = 1) : σ = (finRotate (n+1))⁻¹ := by
  have hz : 0 < σ 0 := Fin.pos_iff_ne_zero.mpr (no_fixed hk ha 0)
  have hs : (∑ i : Fin n, if i.succ < σ i.succ then 1 else 0) = (0 : ℕ) := by
    rw [exc, Fin.sum_univ_succ, if_pos hz] at he
    omega
  have hb (i : Fin n) : (σ i.succ).val ≤ i.val := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (j : Fin n) (_ : j ∈ Finset.univ) => Nat.zero_le (if j.succ < σ j.succ then 1 else 0))).mp hs i (Finset.mem_univ i)
    have hn : ¬ i.succ < σ i.succ := by
      intro h
      simp [h] at hi
    have := lt_of_le_of_ne (le_of_not_gt hn) (no_fixed hk ha i.succ)
    exact Nat.le_of_lt_succ this
  have hsum := Equiv.sum_comp σ (fun i : Fin (n+1) => i.val)
  simp only [Fin.sum_univ_succ, Fin.val_zero, zero_add, Fin.val_succ, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  have hle := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)
  have hlast : (σ 0).val = n := by have := (σ 0).isLt; omega
  have ht : (∑ i : Fin n, (σ i.succ).val) = ∑ i : Fin n, i.val := by omega
  have point (i : Fin n) : (σ i.succ).val = i.val :=
    (Finset.sum_eq_sum_iff_of_le (fun j (_ : j ∈ Finset.univ) => hb j)).mp ht i (Finset.mem_univ i)
  apply Equiv.ext
  intro i
  apply (finRotate (n+1)).injective
  rw [Equiv.Perm.apply_inv_self]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [show σ 0 = Fin.last n from Fin.ext hlast, finRotate_last]
  · have hx : σ j.succ = j.castSucc := Fin.ext (point j)
    rw [hx]
    exact Fin.ext (coe_finRotate_of_ne_last (Fin.castSucc_ne_last j))

theorem count_zero_one {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n+1) :
    countAt (n+1) k 0 = 0 ∧ countAt (n+1) k 1 = 1 := by
  let ρ := finRotate (n+1)
  have ha : Allowed k ρ⁻¹ := (allowed_inv_iff ρ).2 (rotate_allowed hkn)
  have he : exc ρ⁻¹ = 1 := by
    have hz : 0 < ρ⁻¹ 0 := Fin.pos_iff_ne_zero.mpr (no_fixed hk ha 0)
    rw [exc, Fin.sum_univ_succ, if_pos hz]
    have hh (i : Fin n) : ¬i.succ < ρ⁻¹ i.succ :=
      (finRotate_symm_lt_iff_ne_zero i.succ).mpr (Fin.succ_ne_zero i) |>.asymm
    simp [hh]
  constructor
  · rw [countAt,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    intro σ _ h
    exact (cycle_has_excedance hk h.1).ne' h.2
  · apply Finset.card_eq_one.mpr
    refine ⟨ρ⁻¹,?_⟩
    ext σ
    simp only [allPerms_eq_univ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => allowed_one_exc_unique hk h.1 h.2, fun h => h.symm ▸ ⟨ha,he⟩⟩

theorem count_reciprocal {n k d : ℕ} (hk : 2 ≤ k) (hd : d ≤ n) :
    countAt n k d = countAt n k (n-d) := by
  unfold countAt
  rw [allPerms_eq_univ]
  apply Finset.card_bij' (fun σ _ => σ⁻¹) (fun σ _ => σ⁻¹)
  case hi =>
    intro σ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    have := exc_inv_add σ (no_fixed hk h.1)
    exact ⟨(allowed_inv_iff σ).2 h.1, by omega⟩
  case hj =>
    intro σ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
    have := exc_inv_add σ (no_fixed hk h.1)
    exact ⟨(allowed_inv_iff σ).2 h.1, by omega⟩
  case left_inv => simp
  case right_inv => simp

theorem edge_coefficients {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n+1) :
    (E (n+1) k).coeff 0 = 0 ∧ (E (n+1) k).coeff 1 = 1 ∧
    (E (n+1) k).coeff n = 1 ∧ (E (n+1) k).natDegree = n := by
  obtain ⟨h0,h1⟩ := count_zero_one hk hkn
  have htop : countAt (n+1) k n = 1 := by simpa using (count_reciprocal (n:=n+1) (k:=k) (d:=1) hk (by omega)).symm.trans h1
  have hc : (E (n+1) k).coeff n = 1 := by simp [coeff_E,htop]
  refine ⟨by simp [coeff_E,h0],by simp [coeff_E,h1],hc,?_⟩
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero _ (by simp [hc])
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases h : i = n+1
  · subst i
    have hh := count_reciprocal (n:=n+1) (k:=k) (d:=n+1) hk le_rfl
    simp only [Nat.sub_self,h0] at hh
    simp [coeff_E,hh]
  · simp [coeff_E, countAt_of_gt (by omega : n+1 < i)]

end LongCycle
