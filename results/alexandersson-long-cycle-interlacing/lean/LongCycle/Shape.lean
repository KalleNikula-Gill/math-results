import LongCycle.Extrema
import LongCycle.Orders

noncomputable section
namespace LongCycle
open Polynomial

/-- A simple common zero and the exact degrees of both the polynomial and
its quotient by X, for every admissible size. -/
theorem shape_all_sizes (n k : ℕ) (hk : 3 ≤ k) (hkn : k ≤ n) :
    realE n k = X * normalizedE n k ∧
    (normalizedE n k).coeff 0 = 1 ∧
    (normalizedE n k).natDegree = n-2 ∧ (normalizedE n k).Monic := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hpos : 1 ≤ m := by omega
  obtain ⟨hc0,hc1,hcm,hd⟩ := edge_coefficients (by omega : 2 ≤ k) hkn
  have h0 : (realE (m+1) k).coeff 0 = 0 := by simp [realE,hc0]
  have h1 : (normalizedE (m+1) k).coeff 0 = 1 := by simp [normalizedE,realE,coeff_divX,hc1]
  have hm : (normalizedE (m+1) k).coeff (m-1) = 1 := by
    simp [normalizedE,realE,coeff_divX,Nat.sub_add_cancel hpos,hcm]
  have hn : (normalizedE (m+1) k).natDegree = m-1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (by simp [hm])
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    simp [normalizedE,realE,coeff_divX,coeff_eq_zero_of_natDegree_lt (p:=E (m+1) k) (by omega : (E (m+1) k).natDegree < N+1)]
  refine ⟨?_,h1,by simpa only [show m+1-2 = m-1 by omega] using hn,?_⟩
  · simpa [normalizedE,h0] using (X_mul_divX_add (realE (m+1) k)).symm
  · simpa [Monic,leadingCoeff,hn] using hm

end LongCycle
