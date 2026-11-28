import LongCycle.CubicEstimate
import LongCycle.EffectiveOuter
import LongCycle.FixedCutoffInterlacing

noncomputable section
namespace LongCycle
open Series

/-- An explicit simultaneous degree threshold for the original normalized
permutation enumerators, uniform in the cutoff and all root coordinates. -/
theorem cubic_interlacing {n k : ℕ} (hk : 3≤k) (hn : 64*(max k 50)^3≤n) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  let K := max k 50
  have kl : k≤K := le_max_left _ _
  have mid : 50≤K := le_max_right _ _
  have k2 : k^2≤K^2 := Nat.pow_le_pow_left kl 2
  have K2 : 50^2≤K^2 := Nat.pow_le_pow_left mid 2
  have K3 : K^2≤K^3 := Nat.pow_le_pow_right (by omega) (by omega)
  have deg : 64*K^3≤n := hn
  have sq : (4*k)^2≤n := by nlinarith only [k2,K3,deg]
  have kp : (4*(k:ℝ))^2 ≤ n := by exact_mod_cast sq
  have small := (Real.le_sqrt (by positivity) (Nat.cast_nonneg n)).mpr kp
  have big : 16384≤n := by norm_num at K2; omega
  have kn : k≤n := by nlinarith only [sq,hk]
  have lo : 2*k-1≤n := by nlinarith only [sq,hk,Nat.sub_le (2*k) 1]
  apply row_of_principal_bounds hk kn (by omega) (by norm_num : (12/5:ℝ)≤3) le_rfl (powerCenter n)
    (effective_raw_outer_range big (by omega) kn (by linarith only [small]) (by norm_num))
    (endpoint_phase_all_cutoffs (by omega) lo (by norm_num))
  intro s hs
  have back : k-1+1=k := by omega
  exact cubic_middle_errors (by omega : 2≤k-1) (by rwa [back]) hs.1 hs.2

end LongCycle
