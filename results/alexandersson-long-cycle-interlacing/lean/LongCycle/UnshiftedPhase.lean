import LongCycle.PhaseAssembly
import LongCycle.EndpointPhase

noncomputable section
namespace LongCycle

/-- The unshifted phase used at the first two-cycle transition never overshoots
the marker Jπ. This holds for every moving cutoff s₀=n/J>0. -/
theorem unshifted_endpoint {n J : ℕ} (hn : 0 < n) (hJ : 0 < J) :
    (n:ℝ)*principalAngle ((n:ℝ)/(J:ℝ)) ≤ J*Real.pi := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hJ' : (0:ℝ)<J := by exact_mod_cast hJ
  have pos := div_pos hn' hJ'
  rw [principalAngle_positive_axis pos]
  have h := (endpoint_arctan_bounds _ (div_pos Real.pi_pos pos).le).1
  have bound : Real.arctan (Real.pi/(n/J)) ≤ Real.pi/(n/J) := by linarith
  calc
    _ ≤ (n:ℝ)*(Real.pi/(n/J)) := mul_le_mul_of_nonneg_left bound hn'.le
    _ = _ := by field_simp

theorem interlacing_from_unshifted_phase {n k J : ℕ} (hk : 3 ≤ k) (hkn : k ≤ n)
    (hJ : 0 < J) (l u : ℕ → ℝ)
    (width : ∀ j, 1 ≤ j → j < J → (n:ℝ)/J ≤ l j ∧ l j < u j)
    (ordered : ∀ j, 1 ≤ j → j+1 < J → u (j+1) ≤ l j)
    (cross : ∀ j, 1 ≤ j → j < J → scaledValue n k (l j)*scaledValue n k (u j) < 0)
    (upper : ∀ j, 1 ≤ j → j < J → ∀ x ∈ Set.Ioo (l j) (u j), scaledValue n k x = 0 →
      0 < (-1:ℝ)^(j+1)*scaledValue (n+1) k x)
    (bounds : ∀ x ∈ Set.Icc 0 ((n:ℝ)/J), PhaseBoundsAt n k x ((n:ℝ)*principalAngle x)) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0 < n by omega)
  have anti : StrictAnti (fun s => (n:ℝ)*principalAngle s) := by
    intro a b hab
    apply mul_lt_mul_of_pos_left _ hn
    dsimp [principalAngle]
    exact sub_lt_sub_left (Real.arctan_strictMono (div_lt_div_of_pos_right hab Real.pi_pos)) _
  have hend := unshifted_endpoint (by omega : 0 < n) hJ
  apply interlacing_from_phase_and_brackets hk hkn (by positivity) l u width ordered cross upper
    (fun s => (n:ℝ)*principalAngle s) _ (anti.strictAntiOn _) _ _ _ bounds
  · apply Continuous.continuousOn
    exact continuous_const.mul (continuous_iff_continuousAt.mpr fun x => (principalAngle_deriv x).continuousAt)
  · dsimp [principalAngle]
    simp
    ring
  · linarith [Real.pi_pos]
  · intro hh
    exact False.elim (hend.not_gt hh)

end LongCycle
