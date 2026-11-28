import LongCycle.Convergence
import LongCycle.Coordinate

noncomputable section
namespace LongCycle.Series
open PowerSeries
open scoped BigOperators

theorem coefficient_as_weight {k : ℕ} (hk : 2 ≤ k) (n u : ℕ) :
    (u:ℝ)^n*occupancy n k u = ((coeff u (normalized n k):ℤ):ℝ) := by
  by_cases h : u=0
  · subst u
    cases n with
    | zero => simp [occupancy]
    | succ m =>
      have hE : (E (m+1) k).coeff 0 = 0 := by
        by_cases hm : k ≤ m+1
        · exact (edge_coefficients hk hm).1
        · rw [no_short_row (by omega) (by omega)]
          simp
      simp [occupancy,normalized,coeff_zero_eq_constantCoeff_apply,Polynomial.constantCoeff_coe,hE]
  · unfold occupancy
    field_simp [show (u:ℝ) ≠ 0 by exact_mod_cast h]

theorem binomial_occupancy_update {n k u : ℕ} (hk : 2 ≤ k) (hn : k ≤ n+1) (hu : 0<u) :
    (u:ℝ)*(occupancy (n+1) k u - occupancy n k u) =
    ∑ b ∈ Finset.range (u+1), (n.choose (k-1):ℝ)*((b:ℝ)/u)^(k-1)*
      (1-(b:ℝ)/u)^(n+1-k)*occupancy (n+1-k) k (u-b) := by
  have h : ((coeff u (normalized (n+1) k):ℤ):ℝ) =
      (u:ℝ)*((coeff u (normalized n k):ℤ):ℝ) +
      (n.choose (k-1):ℝ)*∑ b ∈ Finset.range (u+1), (b:ℝ)^(k-1)*
        ((coeff (u-b) (normalized (n+1-k) k):ℤ):ℝ) := by exact_mod_cast weight_update hk hn u
  simp only [←coefficient_as_weight hk] at h
  have hu' : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  apply (mul_right_cancel₀ (pow_ne_zero n hu'))
  rw [Finset.sum_mul]
  have conv :
      (∑ b ∈ Finset.range (u+1), ((n.choose (k-1):ℝ)*((b:ℝ)/u)^(k-1)*
        (1-(b:ℝ)/u)^(n+1-k)*occupancy (n+1-k) k (u-b))*(u:ℝ)^n) =
        (n.choose (k-1):ℝ)*∑ b ∈ Finset.range (u+1), (b:ℝ)^(k-1)*
          ((u-b:ℕ):ℝ)^(n+1-k)*occupancy (n+1-k) k (u-b) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    have hb' : b ≤ u := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    have complement : 1-(b:ℝ)/u = ((u-b:ℕ):ℝ)/u := by rw [Nat.cast_sub hb']; field_simp
    have exps : (u:ℝ)^n = (u:ℝ)^(k-1)*(u:ℝ)^(n+1-k) := by rw [←pow_add,show k-1+(n+1-k) = n by omega]
    rw [complement,div_pow,div_pow,exps]
    field_simp
  rw [conv]
  rw [pow_succ] at h
  simp only [← mul_assoc] at h
  linear_combination h

theorem tail_expansion {n k : ℕ} (hk : 2 ≤ k) (hn : 0<n) {s : ℝ} (hs : 0<s) :
    HasSum (fun u : ℕ => (-1:ℝ)^u*(u:ℝ)^n*Real.exp (-s*u)*occupancy n k u)
      (scaledValue n k s) := by
  have ht : ‖negativeCoordinate s‖ < 1 := by simp [negativeCoordinate]; linarith
  apply (expansion_hasSum (k:=k) hn ht).congr_fun
  intro u
  rw [mul_comm (-s) (u:ℝ),Real.exp_nat_mul]
  symm
  change _ * (-Real.exp (-s))^u = _
  rw [neg_pow,←coefficient_as_weight hk]
  ring

end LongCycle.Series
