import LongCycle.PeakHeight
import LongCycle.IncrementGrid

noncomputable section
namespace LongCycle.Series

/-- A completely explicit increment bound beyond the first two-cycle size.
The mode estimate is uniform in the number of colors and has no cutoff. -/
theorem increment_after_transition {n k u : ℕ} (hk : 2≤k) (hn : 2*k-1≤n) (hu : 0<u) :
    relativeIncrement n k u ≤ (u:ℝ)/k+((n:ℝ)/k)/Real.sqrt (3*(k:ℝ)-2) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have grid := increment_grid (n:=m) hk (by omega) hu
  have peak := binMass_mode_le_central (j:=k-1) (n:=m) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one,show 3*((k:ℝ)-1)+1=3*k-2 by ring] at peak
  have jp : ((k:ℝ)-1)=((k-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega : 1≤k),Nat.cast_one]
  rw [jp] at peak
  rw [Nat.cast_succ]
  exact grid.trans (by
    have tmp := mul_le_mul_of_nonneg_left peak (by positivity : (0:ℝ)≤((m:ℝ)+1)/k)
    rw [mul_one_div] at tmp
    linarith)

/-- Uniform across the full two-cycle window above the finite certificate,
including moving indices and all terms in an infinite tail. -/
theorem increment_two_cycle_window {n k j : ℕ} (hn : 256≤n) (lo : 2*k-1≤n) (hi : n≤3*k)
    (cut : (j:ℝ)≤(5/12)*Real.sqrt n) (u : ℕ) :
    0≤relativeIncrement n k u ∧ relativeIncrement n k u ≤ 27/100+abs ((u:ℝ)-j)/16 := by
  have hk : 86≤k := by omega
  have kp : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have big : (86:ℝ)≤k := by exact_mod_cast hk
  have L : (n:ℝ)≤3*k := by exact_mod_cast hi
  by_cases zz : u=0
  · subst u; simp [relativeIncrement]; positivity
  have up : 0<u := by omega
  refine ⟨increment_nonnegative (by omega) (by omega) up,?_⟩
  have hsq := (sq_le_sq₀ (Nat.cast_nonneg j) (mul_nonneg (by norm_num) (Real.sqrt_nonneg (n:ℝ)))).mpr cut
  have sq := Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ)≤n)
  have small : (j:ℝ)/k ≤ 2/25 := by
    apply (div_le_iff₀ kp).mpr
    apply (sq_le_sq₀ (Nat.cast_nonneg j) (by positivity)).mp
    nlinarith only [hsq,sq,L,mul_le_mul_of_nonneg_right big kp.le]
  have height : 16 ≤ Real.sqrt (3*(k:ℝ)-2) :=
    (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have pos : 0<Real.sqrt (3*(k:ℝ)-2) := by linarith
  have ratio : (n:ℝ)/k ≤ 3 := (div_le_iff₀ kp).mpr L
  have peak : ((n:ℝ)/k)/Real.sqrt (3*(k:ℝ)-2) ≤ 3/16 :=
    div_le_div₀ (by norm_num) ratio (by norm_num) height
  have absu : (u:ℝ) ≤ j+abs ((u:ℝ)-j) := by linarith [le_abs_self ((u:ℝ)-j)]
  have sep := div_le_div_of_nonneg_left (abs_nonneg ((u:ℝ)-j)) (by norm_num : (0:ℝ)<16) (by linarith : (16:ℝ) ≤ k)
  have eq := div_le_div_of_nonneg_right absu kp.le
  rw [add_div] at eq
  linarith only [eq,sep,small,peak,increment_after_transition (by omega : 2≤k) lo up]

end LongCycle.Series
