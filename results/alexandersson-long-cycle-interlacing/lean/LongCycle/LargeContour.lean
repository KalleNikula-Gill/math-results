import LongCycle.OuterDisk
import LongCycle.ContourPoleBounds
import LongCycle.DirectHalf

noncomputable section
namespace LongCycle
open Real Complex
open scoped BigOperators

private theorem geometric_degree_bound {n : ℕ} (hn : 256≤n) :
    (9*(n:ℝ)+10)*(10/11:ℝ)^n ≤ (9*256+10)*(10/11:ℝ)^256 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    apply le_trans _ ih
    rw [Nat.cast_succ,pow_succ]
    have nn : (256:ℝ)≤n := by exact_mod_cast hn
    nlinarith only [mul_nonneg (show 0 ≤ (n:ℝ)-10 by linarith only [nn])
      (pow_nonneg (by norm_num : (0:ℝ) ≤ 10/11) n),pow_nonneg (by norm_num : (0:ℝ) ≤ 10/11) n]

/-- The normalized Cauchy remainder with disk exponent at most 3/5. -/
theorem large_contour_residual_bound {n : ℕ} (hn : 256≤n) {s : ℝ} (hs : 0≤s)
    (hsn : s≤3*Real.sqrt n) : contourErrorBound s (3/5) n ≤ 1/20 := by
  have pi10 : Real.pi^2 ≤ 10 :=
    ((sq_le_sq₀ Real.pi_pos.le (by norm_num)).mpr Real.pi_lt_d2.le).trans (by norm_num)
  have sq := (sq_le_sq₀ hs (by positivity : 0≤3*Real.sqrt n)).mpr hsn
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at sq
  have ratio : 11*‖pole s 0‖^2/Real.pi ≤ 4*(9*(n:ℝ)+10) := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    rw [radius_sq]
    have p := mul_le_mul_of_nonneg_left Real.pi_gt_three.le (show 0≤4*(9*(n:ℝ)+10) by positivity)
    nlinarith only [sq,pi10,p,Nat.cast_nonneg (α:=ℝ) n]
  have h := Real.add_one_le_exp (-(1/2:ℝ))
  rw [Real.exp_neg] at h
  have hr : (1/2:ℝ) ≤ 1/Real.exp (1/2) := by rw [div_eq_mul_inv (1:ℝ) (Real.exp (1/2)),one_mul];linarith only [h]
  have ex : Real.exp (1/2)≤2 := by linarith only [(le_div_iff₀ (Real.exp_pos _)).mp hr]
  have ex3 := pow_le_pow_left₀ (Real.exp_pos _).le ex 3
  rw [←Real.exp_nat_mul] at ex3
  have ep : Real.exp (2*(3/5:ℝ))≤8 := (Real.exp_le_exp.mpr (by norm_num : 2*(3/5:ℝ)≤(3:ℕ)*(1/2:ℝ))).trans (by norm_num at ex3 ⊢;exact ex3)
  calc
    contourErrorBound s (3/5) n ≤ (4*(9*(n:ℝ)+10))*8*(10/11:ℝ)^n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul ratio ep (Real.exp_pos _).le (by positivity)
    _ = 32*((9*(n:ℝ)+10)*(10/11:ℝ)^n) := by ring
    _ ≤ 32*((9*256+10)*(10/11:ℝ)^256) :=
      mul_le_mul_of_nonneg_left (geometric_degree_bound hn) (by norm_num)
    _ ≤ _ := by norm_num

/-- Both angular comparisons hold at every k≥3 for the whole part of the
middle band with s≥2k, uniformly in n and the cutoff. -/
theorem halfAngularErrors_large_coordinate {m n : ℕ} (hm : 2≤m) (hn : 256≤n) {s : ℝ}
    (low : 2*((m+1:ℕ):ℝ)≤s) (high : s≤3*Real.sqrt n) : HalfAngularErrors n m s := by
  have hs : 0≤s := (show 0≤2*((m+1:ℕ):ℝ) by positivity).trans low
  have disk (z : ℂ) (hz : ‖z‖≤(6/5)*‖pole s 0‖) :=
    outer_disk_polynomial (k:=m+1) (by omega) low hz
  apply direct_contour_half_of_weight (M:=3/5) (V:=21/50) (by omega) hs disk
  · intro S hS
    calc
      _ ≤ ∑ i ∈ S, contourPoleMajorant i :=
        Finset.sum_le_sum (fun i hi => disk_secondary_majorant hs high disk i (hS i hi))
      _ ≤ ∑' i : ℕ, contourPoleMajorant i :=
        sum_le_hasSum S (fun i _ => by unfold contourPoleMajorant; positivity) contourPoleMajorant_sum.1.hasSum
      _ ≤ _ := contourPoleMajorant_sum.2
  · linarith only [large_contour_residual_bound hn hs high]

end LongCycle
