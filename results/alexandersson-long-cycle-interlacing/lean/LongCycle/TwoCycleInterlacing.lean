import LongCycle.FirstTransition
import LongCycle.TwoCycleOuter
import LongCycle.TwoCycleAngular

noncomputable section
namespace LongCycle
open Series

theorem rescaled_angular_phase_at {n k : ℕ} (hn : 0<n) {s φ H V W : ℝ}
    (hH : 0<H) (unit : V^2+W^2<1)
    (v : |(n:ℝ)*angularValue n k s/H-Real.cos φ|≤V)
    (w : |(((n+1:ℕ):ℝ)*angularValue (n+1) k s-Real.cos (principalAngle s)*((n:ℝ)*angularValue n k s))/
      (H*Real.sin (principalAngle s))+Real.sin φ|≤W) : PhaseBoundsAt n k s φ := by
  let a := fun j : ℕ => (j:ℝ)*‖pole s 0‖^j/(j.factorial:ℝ)
  have pos (j : ℕ) (hp : 0<j) : 0<a j := by
    have rp := norm_pos_iff.mpr (pole_ne_zero s 0)
    dsimp [a]; positivity
  have eqn (j : ℕ) : a j * scaledValue j k s = (j:ℝ)*angularValue j k s := by
    dsimp [a,angularValue]; ring
  refine ⟨a n,a (n+1),H,principalAngle s,V,W,pos _ hn,pos _ (by omega),hH,sin_principalAngle_pos s,?_,?_,unit⟩
  · simpa only [eqn] using v
  · simpa only [eqn] using w

theorem two_cycle_from_angular {n k : ℕ} (hn : 256≤n) (lo : 2*k-1≤n) (hi : n≤3*k)
    (bounds : ∀ s : ℝ, 0≤s → s≤12/5*Real.sqrt n → PhaseBoundsAt n k s ((n:ℝ)*principalAngle s)) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  let J := endpointIndex n (12/5)
  let z := occupancyCenter n k
  have hkn : k≤n := by omega
  have hk : 3≤k := by omega
  have geom := endpoint_geometry (c:=12/5) hn (le_refl _)
  apply interlacing_from_unshifted_phase hk hkn (J:=J) geom.1 (fun j => z j-2/5) (fun j => z j+2/5)
  · intro j hp ht
    have g := occupancy_outer_above_256 (by omega) hkn hi hn hp ht
    change endpointCoordinate n (12/5) ≤ z j-2/5 ∧ z j-2/5 < z j+2/5
    dsimp [z]; constructor <;> linarith
  · intro j hp ht
    have g := occupancyCenters_separated_256 (by omega) hkn hi hn hp (show j<J by omega)
    dsimp [z]; linarith
  · intro j hp ht
    obtain ⟨a,b,_⟩ := two_cycle_outer_signs hn lo hi hp ht
    have h := mul_pos b a
    rw [mul_mul_mul_comm,←pow_add,show j+1+j=1+2*j by omega,pow_add,pow_mul] at h
    norm_num at h
    exact h
  · intro j hp ht x hx hx₀
    exact (two_cycle_outer_signs hn lo hi hp ht).2.2 _ ⟨hx.1.le,hx.2.le⟩ hx₀
  · intro s hs
    exact bounds _ hs.1 (hs.2.trans geom.2.2.2)

theorem two_cycle_interlacing_large {n k : ℕ} (hn : 256≤n) (lo : 2*k≤n) (hi : n≤3*k-1) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  apply two_cycle_from_angular hn (by omega) (by omega)
  intro s hs ht
  obtain ⟨v,w⟩ := TwoCycle.angular_bounds_through_three (by omega : 86≤k) lo hi hs ht
  exact rescaled_angular_phase_at (by omega) (TwoCycle.amplitude_pos _ _) (by norm_num) v w

end LongCycle
