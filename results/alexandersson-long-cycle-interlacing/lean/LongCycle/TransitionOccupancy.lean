import LongCycle.TailDifference
import LongCycle.OccupancyRatio

noncomputable section
namespace LongCycle.Series
open scoped BigOperators

/-- A single cycle contributes exactly one reciprocal color count to the
occupancy expansion. The bottom row and the complementary row at the first
two-cycle transition are both in this range. -/
theorem occupancy_single_cycle {n k u : ℕ} (hk : 2≤k) (hn : k≤n) (h : n<2*k)
    (hu : 0<u) : occupancy n k u = 1/(u:ℝ) := by
  have eq : normalized n k = normalized n n := by
    simp only [normalized,single_eq_E hn h]
  rw [occupancy,eq,single_coeff n (by omega)]
  push_cast
  have hu' : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have pw : (u:ℝ)^n=(u:ℝ)^(n-1)*(u:ℝ) := by
    conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
  rw [pw]
  field_simp

/-- The additional occupancy term when the next size first admits two
cycles is a symmetric binomial grid sum. Its endpoint at zero vanishes. -/
theorem increment_first_transition {k u : ℕ} (hk : 2≤k) (hu : 0<u) :
    relativeIncrement (2*k-1) k u = ((2*k-1:ℕ):ℝ)/(k:ℝ) *
      ∑ b ∈ Finset.range u, binMass (2*k-2) (k-1) ((b:ℝ)/u) := by
  let n := 2*k-1
  let m := 2*k-2
  have hn : n+1-k=k := by dsimp [n]; omega
  have hm : m+1=n := by dsimp [n,m]; omega
  have hx : n-(k-1)=k := by dsimp [n]; omega
  have hnk : k ≤ n := by dsimp [n]; omega
  have hn2 : n < 2*k := by dsimp [n]; omega
  have hu' : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast (show k≠0 by omega)
  have eq := binomial_occupancy_update (n:=n) hk (by omega) hu
  rw [hn] at eq
  have form :
      (u:ℝ)*(occupancy (n+1) k u-occupancy n k u) =
      ∑ b ∈ Finset.range u, binMass n (k-1) ((b:ℝ)/u)*occupancy k k (u-b) := by
    rw [eq,Finset.sum_range_succ]
    simp only [div_self hu',sub_self,zero_pow (by omega : k≠0),mul_zero,zero_mul,add_zero,
      binMass,hx]
  have term (b : ℕ) (hb : b<u) :
      (binMass n (k-1) ((b:ℝ)/u)*occupancy k k (u-b))*(u:ℝ) =
        (n:ℝ)/(k:ℝ)*binMass m (k-1) ((b:ℝ)/u) := by
    rw [occupancy_single_cycle hk (le_refl k) (by omega) (by omega)]
    rw [Nat.cast_sub hb.le]
    have nz : (u:ℝ)-(b:ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hb.ne')
    have mass := binMass_remove m (k-1) (by omega) ((b:ℝ)/u)
    rw [hm,hx,←Nat.cast_succ,show m.succ=n from hm] at mass
    have div : 1-(b:ℝ)/u = ((u:ℝ)-b)/u := by field_simp
    rw [div] at mass
    field_simp [hu'] at mass
    field_simp [hk',nz]
    linear_combination mass
  change relativeIncrement n k u = (n:ℝ)/(k:ℝ)*
    ∑ b ∈ Finset.range u, binMass m (k-1) ((b:ℝ)/u)
  rw [relativeIncrement,occupancy_single_cycle hk hnk hn2 hu]
  have form' := form
  rw [occupancy_single_cycle hk hnk hn2 hu] at form'
  rw [form',div_div_eq_mul_div,div_one,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b hb => term b (Finset.mem_range.mp hb)

end LongCycle.Series
