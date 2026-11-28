import LongCycle.CycleAssembly
import LongCycle.Occupancy

noncomputable section
namespace LongCycle.Series
open PowerSeries
open scoped BigOperators PowerSeries

theorem polynomial_sum_cast {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) :
    ((∑ i ∈ s, f i : Polynomial ℤ) : S) = ∑ i ∈ s, (f i : S) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

theorem normalized_assembly (n k : ℕ) (hk : 2≤k) :
    normalized (n+1) k = ∑ j ∈ (Finset.range (n+2)).filter (k ≤ ·),
      C (n.choose (j-1):ℤ)*normalized j j*normalized (n+1-j) k := by
  unfold normalized
  rw [distinguished_cycle_recurrence n k hk]
  rw [polynomial_sum_cast,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ n+1 := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
  simp only [Polynomial.coe_mul,Polynomial.coe_C]
  rw [show geometric^(n+1) = geometric^j*geometric^(n+1-j) by rw [←pow_add,Nat.add_sub_of_le h]]
  ring

theorem pointed_assembly {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n+1) :
    euler (normalized n k) = ∑ j ∈ (Finset.range (n+1)).filter (k ≤ ·),
      C (n.choose j:ℤ)*normalized (j+1) (j+1)*normalized (n-j) k := by
  let w := fun j => C (n.choose j:ℤ)*normalized (j+1) (j+1)*normalized (n-j) k
  have both := (normalized_rec hk hn).symm.trans (normalized_assembly n k hk)
  rw [Finset.sum_filter, Finset.sum_range_succ'] at both
  simp only [if_neg (by omega : ¬ k≤0), add_zero, Nat.succ_sub_one, Nat.add_sub_add_right] at both
  have id (j : ℕ) : (if k≤j+1 then w j else 0) =
      (if k≤j then w j else 0) + (if k-1=j then w j else 0) := by
    by_cases h : k≤j
    · simp [h,show k≤j+1 by omega,show ¬ k-1=j by omega]
    by_cases e : k-1=j
    · simp [h,e,show k≤j+1 by omega]
    · simp [h,e,show ¬k≤j+1 by omega]
  change euler (normalized n k) + _ = ∑ j ∈ Finset.range (n+1), (if k≤j+1 then w j else 0) at both
  simp_rw [id] at both
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos (Finset.mem_range.mpr (by omega))] at both
  simp only [w,Nat.sub_add_cancel (by omega : 1 ≤ k),show n-(k-1) = n+1-k by omega] at both
  rw [Finset.sum_filter]
  exact add_right_cancel both

/-- Coefficients after distinguishing the color cycle of a marked color.
Both sums are finite; this is the size-biased decomposition used in (6). -/
theorem pointed_weights {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n+1) (u : ℕ) :
    (u:ℤ)*coeff u (normalized n k) =
      ∑ j ∈ (Finset.range (n+1)).filter (k ≤ ·), (n.choose j:ℤ)*
        ∑ b ∈ Finset.range (u+1), (b:ℤ)^j * coeff (u-b) (normalized (n-j) k) := by
  have h := congrArg (coeff (R:=ℤ) u) (pointed_assembly hk hn)
  simp only [map_sum,euler_coeff] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_assoc,coeff_C_mul,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [single_coeff (j+1) (by have := (Finset.mem_filter.mp hj).2; omega), Nat.add_sub_cancel]

end LongCycle.Series
