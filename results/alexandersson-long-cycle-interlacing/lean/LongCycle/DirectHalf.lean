import LongCycle.DirectContour
import LongCycle.SymmetricPoleErrors
import LongCycle.MovingPhase

noncomputable section
namespace LongCycle
open Real Complex
open scoped NNReal BigOperators

/-- Normalize the actual value and signed consecutive-degree difference by
the explicit principal-pole amplitude. -/
theorem halfAngularErrors_of_complex {m n : ℕ} {s : ℝ} (hs : 0≤s)
    (value : ‖(angularValue n (m+1) s:ℂ)-principalContribution n m s‖ ≤
      2*‖poleAmplitude (m+1) s 0‖*(1/2))
    (step : ‖((angularValue (n+1) (m+1) s:ℂ)-(Real.cos (principalAngle s):ℂ)*
      (angularValue n (m+1) s:ℂ)) -
      (principalContribution (n+1) m s-(Real.cos (principalAngle s):ℂ)*principalContribution n m s)‖
      ≤ (2*‖poleAmplitude (m+1) s 0‖)*Real.sin (principalAngle s)*(1/2)) :
    HalfAngularErrors n m s := by
  let H := 2*‖poleAmplitude (m+1) s 0‖
  let θ := principalAngle s
  let φ := principalPhase n m s
  let A := angularValue n (m+1) s
  let N := angularValue (n+1) (m+1) s
  have hp : 0<H := mul_pos (by norm_num) (norm_pos_iff.mpr (poleAmplitude_ne_zero _ _ _))
  have yp : 0<H*Real.sin θ := mul_pos hp (sin_principalAngle_pos _)
  rw [principalContribution_cos _ _ _ hs,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at value
  rw [principalContribution_difference _ _ _ hs,←Complex.ofReal_mul,←Complex.ofReal_sub,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at step
  change |A-H*Real.cos φ|≤H*(1/2) at value
  change |(N-Real.cos θ*A)-(-2*‖poleAmplitude (m+1) s 0‖*Real.sin θ*Real.sin φ)| ≤
    H*Real.sin θ*(1/2) at step
  change |A/H-Real.cos φ|≤1/2 ∧ |(N-Real.cos θ*A)/(H*Real.sin θ)+Real.sin φ|≤1/2
  constructor
  · rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
    simpa only [mul_comm] using value
  · rw [div_add' _ _ _ yp.ne',abs_div,abs_of_pos yp,div_le_iff₀ yp]
    rw [show N-Real.cos θ*A+Real.sin φ*(H*Real.sin θ) =
      (N-Real.cos θ*A)-(-2*‖poleAmplitude (m+1) s 0‖*Real.sin θ*Real.sin φ) by dsimp [H];ring,
      mul_comm (1/2:ℝ)]
    exact step

/-- A direct contour estimate and a weighted bound on any subset of its
interior secondary poles give the angular inequalities throughout the disk. -/
theorem direct_contour_half_of_weight {m n : ℕ} (hm : 1≤m) {s M V : ℝ} (hs : 0≤s)
    (disk : ∀ z : ℂ, ‖z‖ ≤ (6/5)*‖pole s 0‖ →
      ‖((truncatedCycles (m+1) s).map Complex.ofRealHom).eval z‖ ≤ M)
    (weight : ∀ S : Finset ℕ, (∀ i ∈ S, ‖pole s (-((i+1:ℕ):ℤ))‖≤(6/5)*‖pole s 0‖) →
      ∑ i ∈ S, (2*(i:ℝ)+3)*
      (‖poleAmplitude (m+1) s (-((i+1:ℕ):ℤ))‖/‖poleAmplitude (m+1) s 0‖)*
      (‖pole s 0‖/‖pole s (-((i+1:ℕ):ℤ))‖)^n ≤ V)
    (sum_bound : contourErrorBound s M n + V ≤ 1/2) :
    HalfAngularErrors n m s := by
  obtain ⟨r,wide,narrow,_,rest⟩ := direct_contour_errors (k:=m+1) (by omega) hs disk
  let D := interiorPoles s r
  have Rpos := norm_pos_iff.mpr (pole_ne_zero s 0)
  have h0 : (0:ℤ)∈D := (mem_interiorPoles s r 0).mpr (by linarith)
  have eq1 : ‖pole s 1‖=‖pole s 0‖ := by
    simpa only [Nat.cast_zero,zero_add,neg_zero] using pole_norm_symm s 0
  have h1 : (1:ℤ)∈D := (mem_interiorPoles s r 1).mpr (by rw [eq1];linarith)
  have symm (i : ℕ) : -((i+1:ℕ):ℤ)∈D ↔ ((i+1:ℕ):ℤ)+1∈D := by
    simp only [D,mem_interiorPoles,pole_norm_symm]
  have p := symmetric_pole_errors (n:=n) hs D h0 h1 symm (fun S hS =>
    weight S (fun i hi => ((mem_interiorPoles s r _).mp (hS i hi)).le.trans narrow))
  let T (a : ℕ) := ∑ d ∈ D, poleResidueTerm a (m+1) s d
  let Z (a : ℕ) : ℂ := angularValue a (m+1) s
  let P (a : ℕ) := principalContribution a m s
  let c : ℂ := Real.cos (principalAngle s)
  let H := 2*‖poleAmplitude (m+1) s 0‖
  let H' := H*Real.sin (principalAngle s)
  have hn : 0≤H := mul_nonneg (by norm_num) (norm_nonneg _)
  have hn' : 0≤H' := mul_nonneg hn (sin_principalAngle_pos _).le
  let E := contourErrorBound s M n
  have ct := rest n
  change ‖Z n-T n‖≤H*E ∧ ‖(Z (n+1)-T (n+1))-c*(Z n-T n)‖≤H'*E at ct
  change ‖T n-P n‖≤H*V ∧ ‖(T (n+1)-c*T n)-(P (n+1)-c*P n)‖≤H'*V at p
  apply halfAngularErrors_of_complex hs
  · change ‖Z n-P n‖≤H*(1/2)
    calc
      _ ≤ ‖Z n-T n‖+‖T n-P n‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ H*E+H*V := add_le_add ct.1 p.1
      _ ≤ _ := by rw [←mul_add];exact mul_le_mul_of_nonneg_left sum_bound hn
  · change ‖(Z (n+1)-c*Z n)-(P (n+1)-c*P n)‖≤H'*(1/2)
    rw [show (Z (n+1)-c*Z n)-(P (n+1)-c*P n) =
      ((Z (n+1)-T (n+1))-c*(Z n-T n))+((T (n+1)-c*T n)-(P (n+1)-c*P n)) by ring]
    apply (norm_add_le _ _).trans
    exact (add_le_add ct.2 p.2).trans (by rw [←mul_add];exact mul_le_mul_of_nonneg_left sum_bound hn')

end LongCycle
