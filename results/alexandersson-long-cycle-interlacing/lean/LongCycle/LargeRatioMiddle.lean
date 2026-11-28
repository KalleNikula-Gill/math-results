import LongCycle.LargeRatioCutoff
import LongCycle.DirectHalf

noncomputable section
namespace LongCycle
open Complex
open scoped BigOperators

/-- Simultaneous principal-pole estimates for the true enumerator throughout
the large-ratio sector below height 2k, with a uniform numerical margin. -/
theorem large_ratio_middle_half {m n : ℕ} (hm : 10≤m) (hl : 64*(m+1)≤n) {s : ℝ}
    (hs : 0≤s) (ht : s≤3*Real.sqrt n) (hc : s≤2*((m:ℝ)+1)) :
    HalfAngularErrors n m s := by
  let k := m+1
  let D := Tilt.retainedSet k s
  let H := Tilt.principalScale k s
  let H' := H*Real.sin (principalAngle s)
  let T := Tilt.retainedSum k s
  let Z (j : ℕ) : ℂ := angularValue j k s
  let P (j : ℕ) := principalContribution j m s
  let c : ℂ := Real.cos (principalAngle s)
  have hkc : (k:ℝ)=(m:ℝ)+1 := by exact Nat.cast_succ m
  have pc := Tilt.retained_cutoff_errors (k:=k) (n:=n) (by dsimp [k]; omega) hl hs ht
    (by rwa [hkc])
  change ‖Z n-T n‖≤H*(67/1000) ∧
    ‖(Z (n+1)-c*Z n)-(T (n+1)-c*T n)‖≤H'*(64/1000) at pc
  have pairs := retained_integer_pole_errors hm (n:=n) (by omega) hs ht D (fun i => by
    rw [←hkc]
    exact Tilt.mem_retainedSet k s i)
  change ‖T n-P n‖≤H*(21/50) ∧
    ‖(T (n+1)-c*T n)-(P (n+1)-c*P n)‖≤H'*(21/50) at pairs
  have hp : 0≤H := (Tilt.principalScale_pos k s).le
  have hp' : 0≤H' := mul_nonneg hp (sin_principalAngle_pos s).le
  apply halfAngularErrors_of_complex hs
  · change ‖Z n-P n‖≤H*(1/2)
    exact (norm_sub_le_norm_sub_add_norm_sub (Z n) (T n) (P n)).trans
      ((add_le_add pc.1 pairs.1).trans (by change H*(67/1000)+H*(21/50)≤H*(1/2); linarith only [hp]))
  · change ‖(Z (n+1)-c*Z n)-(P (n+1)-c*P n)‖≤H'*(1/2)
    exact (norm_sub_le_norm_sub_add_norm_sub _ (T (n+1)-c*T n) _).trans
      ((add_le_add pc.2 pairs.2).trans (by linarith only [hp']))
end LongCycle
