import LongCycle.Certificate
import LongCycle.Single
import LongCycle.KernelPair
import LongCycle.CertifiedRoot

noncomputable section
namespace LongCycle.Finite
open Polynomial
open scoped BigOperators

def Represents (r : Row) (p : ℤ[X]) := ∀ i, coeff r i = p.coeff i

theorem every_spec {n : ℕ} {f : ℕ → Bool} :
    every n f = true ↔ ∀ i, i < n → f i = true := by simp [every,List.all_eq_true]

theorem out_of_row {r : Row} {i : ℕ} (hi : r.size ≤ i) : coeff r i = 0 := by
  simp [coeff,Array.getElem?_eq_none hi]

theorem outside_E {n k i : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hi : n ≤ i) :
    (E n k).coeff i = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := (edge_coefficients hk hkn).2.2.2
  exact coeff_eq_zero_of_natDegree_lt (p:=E (m+1) k) (by omega)

theorem ofCoeffs_coeff (p : List ℤ) (i : ℕ) :
    (ofCoeffs p).coeff i = (p[i]?.getD 0 : ℤ) := by
  induction p generalizing i with
  | nil => simp [ofCoeffs]
  | cons a p ih =>
    cases i with
    | zero => simp [ofCoeffs]
    | succ i => simp only [ofCoeffs,coeff_add,coeff_C_succ,coeff_X_mul,zero_add,List.getElem?_cons_succ,ih]

theorem represents_quotient {r : Row} {n k : ℕ} (h : Represents r (E n k)) :
    ofCoeffs r.toList.tail = normalizedE n k := by
  ext i
  simp only [ofCoeffs_coeff, List.getElem?_tail, Array.getElem?_toList,
    normalizedE,coeff_divX,realE,Polynomial.coeff_map]
  exact congrArg (fun z : ℤ => (z:ℝ)) (h (i+1))

theorem coeff_insertion {r : Row} {p : ℤ[X]} (h : Represents r p) (m i : ℕ) :
    term m i r = (C (m:ℤ)*X*p + X*(1-X)*p.derivative).coeff i := by
  unfold Represents at h
  have hx (j : ℕ) : (X*p.derivative).coeff j = (j:ℤ)*p.coeff j := by
    cases j <;> simp [coeff_X_mul,coeff_derivative]
    ring
  rw [show C (m:ℤ)*X*p + X*(1-X)*p.derivative =
    C (m:ℤ)*(X*p) + X*p.derivative-X*(X*p.derivative) by ring]
  cases i <;> simp [term,h,coeff_X_mul,hx]
  ring

theorem coeff_convolution {r s : Row} {p q : ℤ[X]} (h : Represents r p) (g : Represents s q) (i : ℕ) :
    mulTerm r s i = (p*q).coeff i := by
  unfold Represents at h g
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [mulTerm,h,g]

theorem represents_two : Represents #[0,1] (E 2 2) := by
  obtain ⟨h₀,h₁,_,_⟩ := edge_coefficients (n:=1) (k:=2) (by decide) (by decide)
  intro i
  rcases i with _ | _ | i
  · exact h₀.symm
  · exact h₁.symm
  · rw [outside_E (by decide) (by decide) (by omega : 2 ≤ i+2)]
    exact out_of_row (by simp)

theorem seeds_model {N : ℕ} {s : Array Record} (hs : seedsValid N s = true) (n : ℕ)
    (hn : 2 ≤ n) (hN : n ≤ N) : Represents (slot s n).p (E n n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h := every_spec.mp hs n (by omega)
    simp only [if_neg (by omega : ¬ n<2)] at h
    by_cases ht : n=2
    · subst n
      simp only [if_true,beq_iff_eq] at h
      rw [h]
      exact represents_two
    simp only [if_neg ht,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    intro i
    by_cases hi : i < m+1
    · have hc := every_spec.mp h.2 i hi
      simp only [beq_iff_eq,Nat.succ_sub_one] at hc
      rw [hc,single_rec m (by omega)]
      exact coeff_insertion (ih m (by omega) (by omega) (by omega)) m i
    · rw [outside_E (by omega) le_rfl (by omega)]
      exact out_of_row (by omega)

theorem rows_model {N k : ℕ} {s rows : Array Record} (hseed : seedsValid N s = true)
    (hk : 3 ≤ k) (hr : rowsValid N k s rows = true) (n : ℕ) (hN : n ≤ N) :
    Represents (slot rows n).p (E n k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have all := every_spec.mp hr n (by omega)
    simp only [Bool.and_eq_true] at all
    have h := all.1.1
    simp only [rowLaw] at h
    by_cases hz : n=0
    · subst n
      simp only [if_true,beq_iff_eq] at h
      rw [h,empty_row]
      intro i; cases i <;> simp [coeff,coeff_one]
    simp only [if_neg hz] at h
    by_cases hs : n<k
    · simp only [if_pos hs,beq_iff_eq] at h
      rw [h,no_short_row (by omega) hs]
      intro i; simp [coeff]
    simp only [if_neg hs] at h
    by_cases hsmall : n<2*k
    · simp only [if_pos hsmall,beq_iff_eq] at h
      rw [h,single_eq_E (by omega) hsmall]
      exact seeds_model hseed n (by omega) hN
    simp only [if_neg hsmall,Bool.and_eq_true,beq_iff_eq] at h
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
    intro i
    by_cases hi : i < m+1
    · have hc := every_spec.mp h.2 i hi
      simp only [beq_iff_eq,Nat.succ_sub_one,choose_correct] at hc
      have prev := ih m (by omega) (by omega)
      have lag := ih (m+1-k) (by omega) (by omega)
      have cyc := seeds_model hseed k (by omega) (by omega)
      rw [hc,coeff_insertion prev,coeff_convolution cyc lag,insertion_recurrence m k (by omega),
        coeff_add,mul_assoc,coeff_C_mul]
      simp only [coeff_add, mul_assoc, coeff_C_mul]
    · rw [outside_E (by omega) (by omega) (by omega)]
      exact out_of_row (by omega)

end LongCycle.Finite
