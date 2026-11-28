import LongCycle.UnshiftedPhase
import LongCycle.TransitionUniform
import LongCycle.TransitionBrackets

noncomputable section
namespace LongCycle
open Series

theorem transition_phase_bounds_at {k : ℕ} (hk : 129 ≤ k) {s : ℝ} (hs : 0 ≤ s)
    (hu : s ≤ endpointCoordinate (2*k-1) (14/5)) :
    PhaseBoundsAt (2*k-1) k s (((2*k-1:ℕ):ℝ)*principalAngle s) := by
  let n := 2*k-1
  have hn : 256 ≤ n := by dsimp [n]; omega
  have upper := (endpoint_geometry (c := 14/5) hn (by norm_num)).2.2.2
  have castn : (n:ℝ)=2*(k:ℝ)-1 := by
    dsimp [n]
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [castn] at upper
  obtain ⟨v,w⟩ := transition_angular_bounds hk hs (hu.trans upper)
  let scale := fun m : ℕ => (m:ℝ)*‖pole s 0‖^m/(m.factorial:ℝ)
  have pos (m : ℕ) (hm : 0<m) : 0<scale m := by
    have rp := norm_pos_iff.mpr (pole_ne_zero s 0)
    dsimp [scale]; positivity
  have convert_scale (m : ℕ) : scale m * scaledValue m k s = (m:ℝ)*angularValue m k s := by
    dsimp [scale,angularValue]; ring
  refine ⟨scale n,scale (n+1),2,principalAngle s,1/8,15/16,pos _ (by omega),pos _ (by omega),
    by norm_num,sin_principalAngle_pos s,?_,?_,by norm_num⟩
  · rw [convert_scale]
    exact v
  · rw [convert_scale,convert_scale]
    exact w

/-- The first transition to two cycles, uniformly over every k≥129.
All analytic estimates concern the defining permutation polynomials. -/
theorem first_transition_large {k : ℕ} (hk : 129 ≤ k) :
    StrictNegativePair (normalizedE (2*k-1) k) (normalizedE (2*k) k) (2*k-1-2) := by
  let n := 2*k-1
  let J := endpointIndex n (14/5)
  let z := powerCenter (2*k-2)
  have hkn : k≤n := by dsimp [n]; omega
  have hn : 256≤n := by dsimp [n]; omega
  have hj := (endpoint_geometry (c := 14/5) hn (by norm_num)).1
  have nnext : n+1=2*k := by dsimp [n]; omega
  have small (j : ℕ) (h : j < J) : (j:ℝ) ≤ (5/12)*Real.sqrt (n:ℝ) := by
    have h' := (Nat.lt_ceil.mp h).le
    change (j:ℝ) ≤ Real.sqrt n / (14/5) at h'
    linarith only [h',Real.sqrt_nonneg (n:ℝ)]
  rw [← nnext]
  apply interlacing_from_unshifted_phase (by omega : 3 ≤ k) hkn (J := J) hj
    (fun j => z j-2/5) (fun j => z j+2/5)
  · intro j hp ht
    have cut := first_transition_outer_range hk hp (c:=14/5) (by norm_num) ht
    exact ⟨cut.1.le,by linarith⟩
  · intro j hp ht
    have bound := small j (by omega)
    have step : ((2*k-2:ℕ):ℝ)+1=n := by exact_mod_cast (show 2*k-2+1=n by dsimp [n]; omega)
    have size := powerWeight_cutoff_size (m:=2*k-2) (by omega) (j:=j) (step ▸ bound)
    have gap := powerCenter_gap (2*k-2) hp
    have four := (le_div_iff₀ (sq_pos_of_pos (show (0:ℝ)<j+1 by positivity))).mpr size
    dsimp [z]
    linarith
  · intro j hp ht
    obtain ⟨ha,hb,_⟩ := first_transition_outer hk hp (small j ht)
    have both := mul_pos hb ha
    rw [mul_mul_mul_comm,←pow_add,show j+1+j=1+2*j by omega,pow_add,pow_mul] at both
    norm_num at both
    exact both
  · intro j hp ht x hx hz
    rw [nnext]
    exact (first_transition_outer_range hk hp (c:=14/5) (by norm_num) ht).2.2 x
      ⟨hx.1.le,hx.2.le⟩ hz
  · intro s hs
    exact transition_phase_bounds_at hk hs.1 hs.2

end LongCycle
