import LongCycle.KernelPair
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown

noncomputable section
namespace LongCycle.Series
open PowerSeries
open scoped PowerSeries BigOperators

abbrev S := PowerSeries ℤ
def geometric : S := PowerSeries.mk 1
def normalized (n k : ℕ) : S := (E n k : S) * geometric^n
def euler (f : S) : S := X * derivative ℤ f

theorem geometric_cancel : geometric * (1-X) = 1 := mk_one_mul_one_sub_eq_one ℤ

theorem geometric_derivative : derivative ℤ geometric = geometric^2 := by
  ext j
  rw [coeff_derivative]
  change coeff j.succ (mk (1 : ℕ → ℤ)) * ((j:ℤ)+1) =
    coeff j ((mk (1 : ℕ → ℤ))^(1+1))
  rw [mk_one_pow_eq_mk_choose_add]
  simp [add_comm]

theorem euler_coeff (f : S) (u : ℕ) : coeff u (euler f) = (u:ℤ)*coeff u f := by
  cases u <;> simp [euler,coeff_succ_X_mul,coeff_derivative,mul_comm]

theorem insertion_normalized (n : ℕ) (p : Polynomial ℤ) (hn : 1 ≤ n) :
    ((Polynomial.C (n:ℤ)*Polynomial.X*p +
         Polynomial.X*(1-Polynomial.X)*p.derivative : Polynomial ℤ) : S) * geometric^(n+1) =
      euler ((p:S)*geometric^n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_X,
    Polynomial.coe_sub,Polynomial.coe_one,euler,Derivation.leibniz,Derivation.leibniz_pow,
    derivative_coe,geometric_derivative,Nat.succ_sub_one,smul_eq_mul,nsmul_eq_mul]
  have h : (PowerSeries.C ((m+1:ℕ):ℤ):S) = (m+1:ℕ) := by simp
  rw [h]
  have cancel := geometric_cancel
  simp only [pow_succ, pow_zero]
  linear_combination (X*(p.derivative:S)*(geometric^m*geometric)) * cancel

theorem normalized_rec {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n+1) :
    normalized (n+1) k = euler (normalized n k) +
      PowerSeries.C (n.choose (k-1):ℤ)*normalized k k*normalized (n+1-k) k := by
  unfold normalized
  rw [insertion_recurrence n k hk,Polynomial.coe_add,add_mul,insertion_normalized n _ (by omega)]
  congr 1
  rw [Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_C]
  have h : geometric^(n+1) = geometric^k*geometric^(n+1-k) := by
    rw [←pow_add,Nat.add_sub_of_le hn]
  rw [h]
  ring

theorem normalized_single_rec (n : ℕ) (hn : 2 ≤ n) :
    normalized (n+1) (n+1) = euler (normalized n n) := by
  unfold normalized
  rw [single_rec n hn,insertion_normalized n _ (by omega)]

theorem two_poly : E 2 2 = Polynomial.X := by
  ext i
  obtain ⟨h₀,h₁,_,hd⟩ := edge_coefficients (n:=1) (k:=2) (by decide) (by decide)
  rcases i with _ | _ | j
  · simpa using h₀
  · simpa using h₁
  · change (E 2 2).natDegree = 1 at hd
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p:=E 2 2) (by omega)]
    simp [Polynomial.coeff_X]

theorem single_coeff (k : ℕ) (hk : 2 ≤ k) (u : ℕ) :
    coeff u (normalized k k) = (u:ℤ)^(k-1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    cases u with
    | zero => simp [normalized,two_poly]
    | succ u =>
      simp only [normalized,two_poly,Polynomial.coe_X,coeff_succ_X_mul]
      change coeff u ((mk (1 : ℕ → ℤ))^(1+1)) = _
      rw [mk_one_pow_eq_mk_choose_add]
      simp [add_comm]
  | succ k hk ih =>
    rw [normalized_single_rec k hk,euler_coeff,ih,show k+1-1=k-1+1 by omega,pow_succ]
    ring

/-- The coefficients in the positive expansion satisfy the occupancy update
before division by u^n. This follows directly from permutation insertion. -/
theorem weight_update {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n+1) (u : ℕ) :
    coeff u (normalized (n+1) k) = (u:ℤ)*coeff u (normalized n k) +
      (n.choose (k-1):ℤ)* ∑ b ∈ Finset.range (u+1), (b:ℤ)^(k-1)*coeff (u-b) (normalized (n+1-k) k) := by
  rw [normalized_rec hk hn,map_add,euler_coeff,mul_assoc,coeff_C_mul,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [single_coeff k hk]

end LongCycle.Series
