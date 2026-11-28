import LongCycle.ContourPoleBounds
import LongCycle.DirectHalf
import LongCycle.SmallContourFinal

noncomputable section
namespace LongCycle
open Real Complex
open scoped BigOperators

private theorem inside_delta {i : ℕ} {s : ℝ}
    (inside : ‖pole s (-(i:ℤ))‖≤(6/5)*‖pole s 0‖) :
    ((2*(i:ℝ)+1)^2-1)*Real.pi^2 ≤ 11/25*‖pole s 0‖^2 := by
  have sq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr inside
  rw [positive_pole_radius_difference,mul_pow] at sq
  linarith only [sq]

private theorem small_coordinate_unique_secondary {s : ℝ} (hs : 0≤s) (h20 : s≤20)
    (i : ℕ) (inside : ‖pole s (-((i+1:ℕ):ℤ))‖≤(6/5)*‖pole s 0‖) : i=0 := by
  have e := inside_delta inside
  push_cast at e
  rw [radius_sq] at e
  have pi2 : 9≤Real.pi^2 := by
    nlinarith only [(sq_le_sq₀ (by norm_num) Real.pi_pos.le).mpr Real.pi_gt_three.le]
  have pi10 : Real.pi^2≤10 :=
    ((sq_le_sq₀ Real.pi_pos.le (by norm_num)).mpr Real.pi_lt_d2.le).trans (by norm_num)
  by_contra h
  have ip : (1:ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
  have order : 24 ≤ (2*((i:ℝ)+1)+1)^2-1 := by
    nlinarith only [(sq_le_sq₀ (by norm_num : (0:ℝ)≤5) (by positivity : 0≤2*((i:ℝ)+1)+1)).mpr
      (show 5≤2*((i:ℝ)+1)+1 by linarith only [ip])]
  have hpi := mul_le_mul order pi2 (by norm_num) (by linarith only [order])
  nlinarith only [e,hpi,pi10,(sq_le_sq₀ hs (by norm_num)).mpr h20]

private theorem first_secondary_power {n : ℕ} (hn : 256≤n) (s : ℝ) :
    (‖pole s 0‖/‖pole s (-((1:ℕ):ℤ))‖)^(n+1) ≤
      (‖pole s 0‖^2/(‖pole s 0‖^2+8*Real.pi^2))^128 := by
  let R := ‖pole s 0‖
  let U := ‖pole s (-((1:ℕ):ℤ))‖
  let v := R/U
  have vp : 0≤v := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have v1 : v≤1 := by
    have h := transition_unit_norm s (-((1:ℕ):ℤ))
    simpa only [v,R,U,poleMultiplier,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)] using h
  have e : U^2=R^2+8*Real.pi^2 := by
    have h := positive_pole_radius_difference s 1
    norm_num at h;exact h
  have ve : v^2=R^2/(R^2+8*Real.pi^2) := by dsimp [v];rw [div_pow,e]
  calc
    v^(n+1) ≤ v^256 := pow_le_pow_of_le_one vp v1 (by omega)
    _ = (v^2)^128 := by rw [←pow_mul]
    _ = _ := by rw [ve]

/-- The bounded-coordinate part of the small-cutoff middle band, using the
checked rational cell cover and the exact possible second pair of poles. -/
theorem halfAngularErrors_small_coordinate {m n : ℕ} (hm : 2≤m) (hk : m+1≤10)
    (hn : 256≤n) {s : ℝ} (hs : 0≤s) (small : s≤2*((m+1:ℕ):ℝ)) : HalfAngularErrors n m s := by
  obtain ⟨M,_,disk,rem,far⟩ := SmallContour.small_cycle_contour_certificate hk hs small hn
  have h20 : s≤20 := by
    have h : ((m+1:ℕ):ℝ)≤10 := by exact_mod_cast hk
    linarith only [small,h]
  apply direct_contour_half_of_weight (M:=M) (V:=1/10^8) (by omega) hs disk
  · intro S hS
    by_cases z : 0∈S
    · have eg : S={0} := by
        ext i
        simp only [Finset.mem_singleton]
        exact ⟨fun hi => small_coordinate_unique_secondary hs h20 i (hS i hi),fun e => e ▸ z⟩
      have inc := hS 0 z
      have ep := inside_delta inc
      norm_num at ep
      have mass := disk_residue_power (n:=n) disk inc
      have power := first_secondary_power hn s
      have combined := mass.trans (mul_le_mul_of_nonneg_left power (Real.exp_pos _).le)
      have finite := (far ep).le
      rw [eg,Finset.sum_singleton]
      norm_num only [Nat.cast_zero,zero_add,mul_zero]
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left combined (by norm_num : (0:ℝ)≤3)).trans
        (by norm_num [mul_assoc] at finite ⊢;exact finite)
    · have eg : S=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i h
        exact z (small_coordinate_unique_secondary hs h20 i (hS i h) ▸ h)
      rw [eg,Finset.sum_empty]
      norm_num
  · change contourErrorBound s M n < 33/1000 at rem
    linarith only [rem]

end LongCycle
