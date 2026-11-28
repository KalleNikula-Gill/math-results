import LongCycle.MovingPhase
import LongCycle.RawOuter
import LongCycle.UniformEndpoint

noncomputable section
namespace LongCycle
open Filter Series
open scoped Topology

private theorem half_endpoint_value {n m J : ℕ} {s : ℝ} (h : HalfAngularErrors n m s)
    (he : |principalPhase n m s-(J:ℝ)*Real.pi| ≤ 3/4) :
    0 < (-1:ℝ)^J * scaledValue n (m+1) s := by
  have cs := endpoint_cosine_margin he
  have v := h.1
  have H : 0 < 2*‖poleAmplitude (m+1) s 0‖ := by
    have := norm_pos_iff.mpr (poleAmplitude_ne_zero (m+1) s 0)
    positivity
  have pos : 0 < ‖pole s 0‖^n := pow_pos (norm_pos_iff.mpr (pole_ne_zero s 0)) _
  have fact : 0 < ((n.factorial:ℕ):ℝ) := by positivity
  rcases Nat.even_or_odd J with even | odd
  · rw [even.neg_one_pow,one_mul] at cs ⊢
    have z : 0<angularValue n (m+1) s/(2*‖poleAmplitude (m+1) s 0‖) := by linarith [(abs_le.mp v).1]
    have zz := (div_pos_iff_of_pos_right H).mp z
    exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right fact).mp zz) pos.le
  · rw [odd.neg_one_pow,neg_one_mul] at cs ⊢
    have z : angularValue n (m+1) s/(2*‖poleAmplitude (m+1) s 0‖)<0 := by linarith [(abs_le.mp v).2]
    have zz : angularValue n (m+1) s < 0 := by simpa using (div_lt_iff₀ H).mp z
    have zzz : ‖pole s 0‖^n*scaledValue n (m+1) s < 0 := by simpa using (div_lt_iff₀ fact).mp zz
    exact neg_pos.mpr (neg_of_mul_neg_right zzz pos.le)

/-- Open brackets of one common width around an indexed center function. -/
def CenterBrackets (n k J : ℕ) (z : ℕ→ℝ) : Prop :=
  (∀ j : ℕ, 1≤j → j<J → (n:ℝ)/J ≤ z j-2/5 ∧ z j-2/5<z j+2/5) ∧
  (∀ j : ℕ, 1≤j → j+1<J → z (j+1)+2/5 ≤ z j-2/5) ∧
  (∀ j : ℕ, 1≤j → j<J → scaledValue n k (z j-2/5)*scaledValue n k (z j+2/5)<0) ∧
    ∀ j : ℕ, 1≤j → j<J → ∀ s ∈ Set.Ioo (z j-2/5) (z j+2/5), scaledValue n k s=0 →
      0<(-1:ℝ)^(j+1)*scaledValue (n+1) k s

/-- Assemble estimates for the actual principal phase on either choice of
centers, including the sign at an endpoint which overshoots an extremum. -/
theorem row_of_principal_bounds {n k : ℕ} {c : ℝ}
    (hk : 3≤k) (hkn : k≤n) (hn : 256≤n) (hc : 12/5≤c) (hc3 : c≤3)
    (z : ℕ→ℝ) (outer : CenterBrackets n k (endpointIndex n c) z)
    (he : |principalPhase n (k-1) (endpointCoordinate n c) -
      (endpointIndex n c : ℝ)*Real.pi| ≤ 3/4)
    (middle : ∀ s ∈ Set.Icc 0 (c*Real.sqrt n), HalfAngularErrors n (k-1) s) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  let m := k-1
  have back : m+1=k := by dsimp [m]; omega
  have mp : 1≤m := by dsimp [m]; omega
  let s₀ := endpointCoordinate n c
  let φ := principalPhase n m
  have ge := endpoint_geometry (n:=n) hn hc
  have lo : 0≤s₀ := (by positivity : 0≤2*Real.sqrt n).trans ge.2.2.1
  have up : s₀≤c*Real.sqrt n := ge.2.2.2
  obtain ⟨width,order,cross,upper⟩ := outer
  apply interlacing_from_phase_and_brackets hk hkn (J:=endpointIndex n c) (s₀:=s₀) lo
    (fun j => z j-2/5) (fun j => z j+2/5) width order cross upper φ
  · exact fun x _ => (principalPhase_deriv n m x).continuousAt.continuousWithinAt
  · apply (principalPhase_strictAnti (n:=n) (k:=k) hn hk).mono
    exact Set.Icc_subset_Icc le_rfl (up.trans (mul_le_mul_of_nonneg_right hc3 (Real.sqrt_nonneg _)))
  · exact principalPhase_zero n m mp
  · change principalPhase n (k-1) (endpointCoordinate n c) < ((endpointIndex n c:ℝ)+1)*Real.pi
    linarith only [(abs_le.mp he).2,Real.pi_gt_three]
  · intro _
    rw [←back]
    exact half_endpoint_value (middle _ ⟨lo,up⟩) he
  · intro s hs
    rw [←back]
    exact phaseBounds_of_halfAngularErrors (middle s ⟨hs.1,hs.2.trans up⟩)

/-- With the cycle cutoff fixed there is one degree threshold for the entire
strict interlacing of the two permutation polynomials, including both tails. -/
theorem eventually_interlacing_fixed_cutoff (k : ℕ) (hk : 3≤k) :
    ∀ᶠ n : ℕ in atTop, StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  have mp : 1≤k-1 := by omega
  filter_upwards [fixed_raw_outer_range k (by omega),fixed_cutoff_full_middle_errors mp,
    eventually_ge_atTop 400,eventually_ge_atTop (2*k)] with n raw mid hn hnk
  exact row_of_principal_bounds hk (by omega) (by omega) (by norm_num : (12/5:ℝ)≤14/5)
    (by norm_num) (powerCenter n) (raw (14/5) (by norm_num))
    (endpoint_phase_all_cutoffs hn (by omega) (by norm_num)) mid

theorem fixed_cutoff_degree_threshold (k : ℕ) (hk : 3≤k) :
    ∃ N : ℕ, ∀ n ≥ N, StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) :=
  eventually_atTop.mp (eventually_interlacing_fixed_cutoff k hk)

end LongCycle

