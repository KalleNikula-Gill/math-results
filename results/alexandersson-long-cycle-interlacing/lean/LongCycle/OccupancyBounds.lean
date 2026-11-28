import LongCycle.ColorCycle
import LongCycle.TailDifference

noncomputable section
namespace LongCycle.Series
open PowerSeries
open scoped BigOperators

def binMass (n j : ℕ) (x : ℝ) := (n.choose j:ℝ)*x^j*(1-x)^(n-j)

theorem color_decomposition {n k u : ℕ} (hk : 2≤k) (hn : k≤n+1) (hu : 0<u) :
    (u:ℝ)*occupancy n k u = ∑ b ∈ Finset.range (u+1),
      ∑ j ∈ (Finset.range (n+1)).filter (k ≤ ·),
        binMass n j ((b:ℝ)/u)*occupancy (n-j) k (u-b) := by
  have hc : (u:ℝ)*((coeff u (normalized n k):ℤ):ℝ) =
      ∑ j ∈ (Finset.range (n+1)).filter (k ≤ ·), (n.choose j:ℝ)*
        ∑ b ∈ Finset.range (u+1), (b:ℝ)^j * ((coeff (u-b) (normalized (n-j) k):ℤ):ℝ) := by
    exact_mod_cast pointed_weights hk hn u
  have hu' : (u:ℝ)≠0 := by exact_mod_cast hu.ne'
  apply (mul_right_cancel₀ (pow_ne_zero n hu'))
  calc
    _ = (u:ℝ)*((coeff u (normalized n k):ℤ):ℝ) := by rw [←coefficient_as_weight hk]; ring
    _ = _ := hc
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hb
      have hp : b≤u := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
      have jp : j≤n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      have diff : 1-(b:ℝ)/u = ((u-b:ℕ):ℝ)/u := by rw [Nat.cast_sub hp]; field_simp
      rw [←coefficient_as_weight hk,binMass,diff,div_pow,div_pow,
        show (u:ℝ)^n = (u:ℝ)^j*(u:ℝ)^(n-j) by rw [←pow_add,Nat.add_sub_of_le jp]]
      field_simp

theorem binMass_nonneg {x : ℝ} (hx : x ∈ Set.Icc 0 1) (n j : ℕ) : 0 ≤ binMass n j x :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 _)) (pow_nonneg (sub_nonneg.mpr hx.2) _)

theorem binMass_total (n : ℕ) (x : ℝ) : ∑ j ∈ Finset.range (n+1), binMass n j x = 1 := by
  calc
    _ = (x+(1-x))^n := by rw [add_pow]; apply Finset.sum_congr rfl; intro j _; unfold binMass; ring
    _ = _ := by simp

theorem occupancy_zero_balls (k u : ℕ) :
    occupancy 0 k u = (if u=0 then 1 else 0) := by
  simp [occupancy,normalized,empty_row,coeff_one]

theorem occupancy_upper (k : ℕ) (hk : 2≤k) (u n : ℕ) : occupancy n k u ≤ 1 := by
  induction u using Nat.strong_induction_on generalizing n with
  | h u ih =>
    by_cases z : n=0
    · subst n; rw [occupancy_zero_balls]; split <;> norm_num
    by_cases uz : u=0
    · subst u; simp [occupancy, zero_pow z]
    by_cases ht : n<k
    · simp [occupancy,normalized,no_short_row (by omega : 0<n) ht]
    have up : (0:ℝ)<u := by exact_mod_cast (show 0<u by omega)
    let I := (Finset.range (n+1)).filter (k≤·)
    let f (b : ℕ) := ∑ j ∈ I, binMass n j ((b:ℝ)/u)*occupancy (n-j) k (u-b)
    have h := color_decomposition (n:=n) (u:=u) hk (by omega) (by omega)
    change (u:ℝ)*occupancy n k u = ∑ b ∈ Finset.range (u+1), f b at h
    have h₀ : f 0 = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := (Finset.mem_filter.mp hj).2
      simp [binMass,zero_pow (by omega : j≠0)]
    have hbound (b : ℕ) (hb : b<u) : f (b+1) ≤ 1 := by
      have hx : ((b+1:ℕ):ℝ)/u ∈ Set.Icc 0 1 :=
        ⟨div_nonneg (Nat.cast_nonneg _) up.le,(div_le_one up).2 (by exact_mod_cast (show b+1≤u by omega))⟩
      have hb' (j : ℕ) := ih (u-(b+1)) (by omega) (n-j)
      calc
        _ ≤ ∑ j ∈ I, binMass n j ((b+1:ℕ)/ (u:ℝ)) := by
          exact Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (binMass_nonneg hx n j) (hb' j)
        _ ≤ ∑ j ∈ Finset.range (n+1), binMass n j ((b+1:ℕ)/(u:ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => binMass_nonneg hx n j
        _ = 1 := binMass_total _ _
    apply le_of_mul_le_mul_left _ up
    rw [h,Finset.sum_range_succ',h₀,add_zero,mul_one]
    exact (Finset.sum_le_sum fun b hb => hbound b (Finset.mem_range.mp hb)).trans_eq (by simp)

end LongCycle.Series
