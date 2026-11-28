import LongCycle.Convergence
import LongCycle.Occupancy

noncomputable section
namespace LongCycle.Series
open scoped BigOperators

def mass (n k u : ℕ) (s : ℝ) :=
  (u:ℝ)^n * Real.exp (-s*u) * occupancy n k u

def relativeIncrement (n k u : ℕ) :=
  (u:ℝ)*(occupancy (n+1) k u - occupancy n k u)/occupancy n k u

theorem mass_pos {k n u : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) (hu : 0<u) (s : ℝ) :
    0 < mass n k u s := by
  have hx : (0:ℝ)<u := by exact_mod_cast hu
  have hq := (one_div_pos.mpr hx).trans_le (occupancy_lower hk hn hu)
  exact mul_pos (mul_pos (pow_pos hx _) (Real.exp_pos _)) hq

theorem occupancy_nonnegative {k n u : ℕ} (hk : 2 ≤ k) : 0 ≤ occupancy n k u := by
  by_cases h : n=0
  · subst n
    simp [occupancy,normalized,empty_row,PowerSeries.coeff_one]
    split <;> norm_num
  by_cases z : u=0
  · subst u
    simp [occupancy,zero_pow h]
  by_cases ht : n<k
  · simp [occupancy,normalized,no_short_row (by omega : 0<n) ht]
  · exact (by positivity : (0:ℝ) ≤ 1/u).trans (occupancy_lower hk (by omega) (by omega))

theorem monotone_occupancy {n k u : ℕ} (hk : 2 ≤ k) (hn : k ≤ n+1) (hu : 0<u) :
    occupancy n k u ≤ occupancy (n+1) k u := by
  have h := binomial_occupancy_update hk hn hu
  have z : 0 ≤ (u:ℝ)*(occupancy (n+1) k u - occupancy n k u) := by
    rw [h]
    apply Finset.sum_nonneg
    intro b hb
    have hbu : b ≤ u := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    have up : (0:ℝ)<u := by exact_mod_cast hu
    have bp : 0 ≤ 1-(b:ℝ)/u := sub_nonneg.mpr ((div_le_one up).2 (by exact_mod_cast hbu))
    exact mul_nonneg (by positivity) (occupancy_nonnegative hk)
  have up : (0:ℝ)<u := by exact_mod_cast hu
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right z up)

theorem increment_nonnegative {n k u : ℕ} (hk : 2 ≤ k) (hn : k ≤ n+1) (hu : 0<u) :
    0 ≤ relativeIncrement n k u := by
  unfold relativeIncrement
  apply div_nonneg _ (occupancy_nonnegative hk)
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (monotone_occupancy hk hn hu))

/-- The exact consecutive-row series at the center of each outer bracket. -/
theorem shifted_tail {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) {s : ℝ} (hs : 0<s) (j : ℝ) :
    HasSum (fun u : ℕ => (-1:ℝ)^u*mass n k u s*((u:ℝ)-j+relativeIncrement n k u))
      (scaledValue (n+1) k s-j*scaledValue n k s) := by
  apply ((tail_expansion (n:=n+1) hk (by omega) hs).sub
    ((tail_expansion (n:=n) hk (by omega) hs).mul_left j)).congr_fun
  intro u
  by_cases h : u=0
  · subst u
    simp [mass,relativeIncrement,zero_pow (by omega : n≠0)]
  have hu : 0<u := by omega
  have up : (0:ℝ)<u := by exact_mod_cast hu
  have hq := (one_div_pos.mpr up).trans_le (occupancy_lower hk hn hu)
  simp only [mass,relativeIncrement,pow_succ]
  field_simp [hq.ne']
  ring

end LongCycle.Series
