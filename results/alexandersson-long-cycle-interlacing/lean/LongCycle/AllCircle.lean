import LongCycle.MovingCircle
import LongCycle.SmallSlope

noncomputable section
namespace LongCycle
open Real Complex
open scoped NNReal BigOperators

private def northMod (s : ℝ) (i : ℕ) := ‖pole s (-(i:ℤ))‖
private def northOrd (i : ℕ) := (2*(i:ℝ)+1)*Real.pi

private theorem northMod_sq (s : ℝ) (i : ℕ) : (northMod s i)^2 = s^2+(northOrd i)^2 := by
  dsimp [northMod,northOrd]; rw [pole_norm_sq]; push_cast;ring

private theorem northOrd_nonneg (i : ℕ) : 0≤northOrd i := by dsimp [northOrd];positivity

private theorem northMod_mono (s : ℝ) : Monotone (northMod s) := by
  intro i j hij
  have ij : (i:ℝ)≤ j := by exact_mod_cast hij
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change (northMod s i)^2 ≤ (northMod s j)^2
  rw [northMod_sq,northMod_sq]
  apply add_le_add_left
  apply (sq_le_sq₀ (northOrd_nonneg _) (northOrd_nonneg _)).mpr
  unfold northOrd
  exact mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le

private theorem quarter_mod_le {s : ℝ} {i : ℕ} (h : (21/20)*‖pole s 0‖ ≤ northMod s i) :
    northMod s i ≤ 4*northOrd i := by
  have A := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr h
  rw [mul_pow,radius_sq] at A
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (northOrd_nonneg _))).mp
  change (21/20)^2 * (s^2+Real.pi^2) ≤ (northMod s i)^2 at A
  change (northMod s i)^2 ≤ (4*northOrd i)^2
  nlinarith only [A,northMod_sq s i,sq_nonneg Real.pi]

/-- A radius above the principal poles with uniform clearance from the whole
pole lattice. Covers s=0, small s and moving s simultaneously. -/
theorem circle_with_clearance (s : ℝ) :
    ∃ r : ℝ≥0, 11/10*‖pole s 0‖ ≤ (r:ℝ) ∧ (r:ℝ) ≤ 6/5*‖pole s 0‖ ∧
      ∀ d : ℤ, 1/5 ≤ |(r:ℝ)-‖pole s d‖| := by
  let R := ‖pole s 0‖
  let a := 11/10*R
  have Rp : 0<R := norm_pos_iff.mpr (pole_ne_zero s 0)
  have Rpi : Real.pi ≤ R := by
    apply (sq_le_sq₀ Real.pi_pos.le Rp.le).mp
    rw [show R^2=s^2+Real.pi^2 from radius_sq s]
    nlinarith only [sq_nonneg s]
  have ap : 0≤a := by dsimp [a]; positivity
  have finish (v : ℝ) (av : a≤v) (vu : v≤6/5*R) (clear : ∀ i, 1/5≤|v-northMod s i|) :
      ∃ r : ℝ≥0, 11/10*R≤(r:ℝ) ∧ (r:ℝ)≤6/5*R ∧ ∀ d : ℤ, 1/5≤|(r:ℝ)-‖pole s d‖| := by
    refine ⟨⟨v,ap.trans av⟩,av,vu,?_⟩
    intro d
    cases d with
    | ofNat i =>
      cases i with
      | zero => simpa [northMod] using clear 0
      | succ i =>
        have h := pole_norm_symm s i
        change 1/5≤|v-‖pole s (↑(i+1:ℕ))‖|
        rw [Nat.cast_add,Nat.cast_one,h]
        exact clear i
    | negSucc i =>
      convert clear (i+1) using 2
  by_cases small : R<4
  · apply finish a le_rfl (by dsimp [a]; linarith)
    intro i
    by_cases iz : i=0
    · subst i
      have nr : northMod s 0=R := by simp [R,northMod]
      rw [nr,abs_of_nonneg (by dsimp [a];linarith)]
      dsimp [a]; linarith only [Rpi,Real.pi_gt_three]
    have ip : (1:ℝ)≤ i := by exact_mod_cast (by omega : 1 ≤ i)
    have lower : 3*Real.pi ≤ northOrd i := by dsimp [northOrd]; nlinarith only [mul_le_mul_of_nonneg_right ip Real.pi_pos.le]
    have yl : northOrd i ≤ northMod s i := (sq_le_sq₀ (northOrd_nonneg _) (norm_nonneg _)).mp
      (by change (northOrd i)^2 ≤ (northMod s i)^2; rw [northMod_sq]; nlinarith only [sq_nonneg s])
    have nega : a ≤ northMod s i := by dsimp [a]; linarith only [small,lower,yl,Real.pi_gt_three]
    rw [abs_of_nonpos (sub_nonpos.mpr nega)]
    dsimp [a];linarith only [small,lower,yl,Real.pi_gt_three]
  have R4 : 4≤R := le_of_not_gt small
  by_cases h : ∀ i, 1/5 ≤ |a-northMod s i|
  · exact finish a le_rfl (by dsimp [a]; linarith) h
  push_neg at h
  obtain ⟨i,hi⟩ := h
  obtain ⟨ilo,ihi⟩ := abs_lt.mp hi
  apply finish (a+2/5) (by linarith) (by dsimp [a];linarith)
  intro j
  by_contra! near
  obtain ⟨jlo,jhi⟩ := abs_lt.mp near
  have order : northMod s i < northMod s j := by linarith only [ilo,ihi,jlo,jhi]
  have ij : i<j := by
    by_contra! h
    exact order.not_ge (northMod_mono s h)
  have ij' : (i:ℝ)+1≤ j := by exact_mod_cast ij
  have oi := quarter_mod_le (i:=i) (s:=s) (by change (21/20)*R ≤ _; dsimp [a] at ilo ihi; linarith only [R4,ihi])
  have oj := quarter_mod_le (i:=j) (s:=s) (by change (21/20)*R ≤ _; dsimp [a] at jlo jhi; linarith only [R4,jhi])
  have sum : 0 < northOrd i+northOrd j := by dsimp [northOrd]; positivity
  have sep : 6 ≤ northOrd j - northOrd i := by
    dsimp [northOrd]
    nlinarith only [mul_le_mul_of_nonneg_right ij' Real.pi_pos.le,Real.pi_gt_three]
  have diff : northMod s j - northMod s i < 4/5 := by linarith only [ilo,ihi,jlo,jhi]
  have y1 := mul_le_mul_of_nonneg_right sep sum.le
  have y2 := mul_lt_mul_of_pos_right diff (add_pos (norm_pos_iff.mpr (pole_ne_zero s _))
    (norm_pos_iff.mpr (pole_ne_zero s _)) : 0<northMod s j+northMod s i)
  nlinarith only [northMod_sq s i,northMod_sq s j,y1,y2,oi,oj,sum]

/-- Every circle with the stated clearance admits the uniform 11 denominator
bound. The logarithm near 1 finds a pole whenever the denominator is small. -/
theorem uniform_circle_denominator {s : ℝ} {z : ℂ} (clear : ∀ d : ℤ, 1/5 ≤ ‖z-pole s d‖) :
    1/11 ≤ ‖1+Complex.exp (z-s)‖ := by
  let v : ℂ := -(1+Complex.exp (z-s))
  have ve : 1+v = -Complex.exp (z-s) := by dsimp [v];ring
  have nz : 1+v ≠ 0 := by rw [ve]; exact neg_ne_zero.mpr (Complex.exp_ne_zero _)
  by_contra! bad
  have vsmall : ‖v‖<1/11 := by simpa only [v,norm_neg] using bad
  have logsmall := Complex.norm_log_one_add_half_le_self (show ‖v‖≤1/2 by linarith)
  let w := Complex.log (1+v)
  have hit : 1+Complex.exp ((z-w)-s)=0 := by
    rw [show (z-w)-s=(z-s)-w by ring,Complex.exp_sub,show Complex.exp w = _ from Complex.exp_log nz,
      ve,div_neg,div_self (Complex.exp_ne_zero _)]
    ring
  obtain ⟨d,eq⟩ := (denominator_zero_iff s (z-w)).mp hit
  have c := clear d
  rw [←eq,sub_sub_cancel] at c
  linarith only [c,logsmall,vsmall]

end LongCycle
