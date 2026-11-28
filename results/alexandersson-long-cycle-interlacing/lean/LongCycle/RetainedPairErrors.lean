import LongCycle.RetainedSecondary
import LongCycle.TransitionUniform

noncomputable section
namespace LongCycle
open Real Complex
open scoped BigOperators ComplexConjugate

private theorem pole_pair_conjugate (s : ℝ) (i : ℕ) :
    pole s ((i:ℤ)+1) = conj (pole s (-(i:ℤ))) := by
  apply Complex.ext <;> simp [pole,Complex.mul_re,Complex.mul_im]
  ring

theorem amplitude_pair_conjugate (k : ℕ) (s : ℝ) (i : ℕ) :
    poleAmplitude k s ((i:ℤ)+1) = conj (poleAmplitude k s (-(i:ℤ))) := by
  simp [poleAmplitude,pole_pair_conjugate,real_poly_conjugate,←Complex.exp_conj]

def poleResidueTerm (n k : ℕ) (s : ℝ) (d : ℤ) : ℂ :=
  poleAmplitude k s d*(poleMultiplier s d)^n

theorem poleResidueTerm_pair (n k : ℕ) (s : ℝ) (i : ℕ) :
    poleResidueTerm n k s ((i:ℤ)+1) = conj (poleResidueTerm n k s (-(i:ℤ))) := by
  simp [poleResidueTerm,poleMultiplier,amplitude_pair_conjugate,pole_pair_conjugate]

/-- Sum of a finite family of positive secondary poles and their conjugates.
Index zero in D denotes the pair with imaginary parts ±3π. -/
def secondaryPairSum (D : Finset ℕ) (n k : ℕ) (s : ℝ) : ℂ :=
  ∑ i ∈ D, (poleResidueTerm n k s (-((i+1:ℕ):ℤ)) + poleResidueTerm n k s (((i+1:ℕ):ℤ)+1))

set_option maxHeartbeats 600000 in
/-- A weighted finite sum of positive representatives controls the conjugate
pairs in both consecutive-degree comparisons. -/
theorem secondary_pair_errors_of_sum {m n : ℕ} {s V : ℝ} (hs : 0≤s) (D : Finset ℕ)
    (weight : ∑ i ∈ D, (2*(i:ℝ)+3)*
      (‖poleAmplitude (m+1) s (-((i+1:ℕ):ℤ))‖/‖poleAmplitude (m+1) s 0‖)*
      (‖pole s 0‖/‖pole s (-((i+1:ℕ):ℤ))‖)^n ≤ V) :
    let H := 2*‖poleAmplitude (m+1) s 0‖
    let θ := principalAngle s
    ‖secondaryPairSum D n (m+1) s‖ ≤ H*V ∧
    ‖secondaryPairSum D (n+1) (m+1) s - (Real.cos θ:ℂ)*secondaryPairSum D n (m+1) s‖ ≤
      H*Real.sin θ*V := by
  let t (d : ℤ) := poleResidueTerm n (m+1) s d
  let a (i : ℕ) : ℤ := -((i+1:ℕ):ℤ)
  let b (i : ℕ) : ℤ := ((i+1:ℕ):ℤ)+1
  let c : ℂ := Real.cos (principalAngle s)
  let y := Real.sin (principalAngle s)
  let M := ‖poleAmplitude (m+1) s 0‖
  have mp : 0<M := norm_pos_iff.mpr (poleAmplitude_ne_zero _ _ _)
  have yp : 0<y := sin_principalAngle_pos s
  have nt (d : ℤ) : ‖t d‖ = ‖poleAmplitude (m+1) s d‖*(‖pole s 0‖/‖pole s d‖)^n := by
    simp only [t,poleResidueTerm,poleMultiplier,norm_mul,norm_pow,norm_div,Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
  have eq (i : ℕ) : ‖t (b i)‖ = ‖t (a i)‖ := by
    change ‖poleResidueTerm n (m+1) s (((i+1:ℕ):ℤ)+1)‖=‖poleResidueTerm n (m+1) s (-((i+1:ℕ):ℤ))‖
    rw [poleResidueTerm_pair,Complex.norm_conj]
  let B (i : ℕ) := (2*(i:ℝ)+3)*‖t (a i)‖/M
  have hsum : ∑ i ∈ D, B i ≤ V := by
    apply le_trans _ weight
    apply Finset.sum_le_sum
    intro i _
    dsimp [B]
    rw [nt]
    apply le_of_eq
    dsimp [M,a]; ring
  have ratio (i : ℕ) : (2*(i:ℝ)+3)*‖t (a i)‖ = M*B i := by
    dsimp [B]; field_simp
  have ab (i : ℕ) : ‖t (a i)+t (b i)‖ ≤ (2*M)*B i := by
    have v := norm_add_le (t (a i)) (t (b i))
    rw [eq] at v
    nlinarith only [v,ratio i,norm_nonneg (t (a i)),mul_nonneg (Nat.cast_nonneg i) (norm_nonneg (t (a i)))]
  have dif (d : ℤ) : poleResidueTerm (n+1) (m+1) s d - c*t d = t d*(poleMultiplier s d-c) := by
    simp only [t,poleResidueTerm,pow_succ]; ring
  have ang (i : ℕ) (d : ℤ) (pair : d=a i ∨ d=b i) : ‖poleMultiplier s d-c‖ ≤ (2*(i:ℝ)+3)*y := by
    have omegaR : |1-2*(d:ℝ)| = 2*(i:ℝ)+3 := by
      rcases pair with rfl|rfl
      · dsimp [a]; push_cast; rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) i])]; ring
      · dsimp [b]; push_cast; rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) i])]; ring
    simpa only [omegaR] using poleMultiplier_angle_bound hs d
  have single (i : ℕ) (d : ℤ) (pair : d=a i ∨ d=b i) :
      ‖poleResidueTerm (n+1) (m+1) s d - c*t d‖ ≤ M*y*B i := by
    rw [dif,norm_mul]
    have bound := mul_le_mul_of_nonneg_left (ang i d pair) (norm_nonneg (t d))
    have dnorm : ‖t d‖=‖t (a i)‖ := pair.elim (fun h => by rw [h]) (fun h => by rw [h,eq])
    rw [dnorm] at bound
    calc
      _ = ‖t (a i)‖*‖poleMultiplier s d-c‖ := by rw [dnorm]
      _ ≤ _ := bound
      _ = _ := by linear_combination y*ratio i
  dsimp only
  constructor
  · unfold secondaryPairSum
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => ab i)).trans
      (by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)))
  · simp only [secondaryPairSum,Finset.mul_sum,←Finset.sum_sub_distrib]
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ i ∈ D, (2*M*y)*B i := by
        apply Finset.sum_le_sum; intro i _
        change ‖(_+_)-c*(t (a i)+t (b i))‖ ≤ _
        rw [show poleResidueTerm (n+1) (m+1) s (a i)+poleResidueTerm (n+1) (m+1) s (b i)-
          c*(t (a i)+t (b i)) = (poleResidueTerm (n+1) (m+1) s (a i)-c*t (a i))+
            (poleResidueTerm (n+1) (m+1) s (b i)-c*t (b i)) by ring]
        apply (norm_add_le _ _).trans
        linarith only [single i _ (Or.inl rfl),single i _ (Or.inr rfl)]
      _ ≤ _ := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)

set_option maxHeartbeats 600000 in
/-- The actual value and difference of the retained secondary-pole sum at
two consecutive degrees, in the normalization of the comparison theorem. -/
theorem retained_secondary_pair_errors {m n : ℕ} {s : ℝ} (hm : 10≤m) (hn : 256≤n)
    (hs : 0≤s) (hsn : s≤3*Real.sqrt n) (D : Finset ℕ)
    (hd : ∀ i ∈ D, Real.exp (-(1/(2*((m:ℝ)+1)))) ≤
      ‖pole s 0‖/‖pole s (-((i+1:ℕ):ℤ))‖) :
    let H := 2*‖poleAmplitude (m+1) s 0‖
    let θ := principalAngle s
    ‖secondaryPairSum D n (m+1) s‖ ≤ H*(21/50) ∧
    ‖secondaryPairSum D (n+1) (m+1) s - (Real.cos θ:ℂ)*secondaryPairSum D n (m+1) s‖ ≤
      H*Real.sin θ*(21/50) := by
  exact secondary_pair_errors_of_sum hs D (retained_secondary_sum hm hn hs hsn D hd)

end LongCycle
