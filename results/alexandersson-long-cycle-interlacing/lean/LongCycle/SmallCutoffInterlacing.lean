import LongCycle.SmallOuter
import LongCycle.SmallCutoffMiddle
import LongCycle.FixedCutoffInterlacing

noncomputable section
namespace LongCycle
open Series

/-- The analytic proof above the finite base, for every minimum cycle
length from three through ten. -/
theorem small_cutoff_interlacing {n k : ℕ} (hn : 288≤n) (hk : 3≤k) (ku : k≤10) :
    StrictNegativePair (normalizedE n k) (normalizedE (n+1) k) (n-2) := by
  have z := small_cutoff_endpoint_phase (n:=n) (by omega) ku
  exact row_of_principal_bounds hk (by omega) (by omega) (by norm_num : (12/5:ℝ)≤3) le_rfl
    (powerCenter n) (small_cutoff_outer hn (by omega) ku) (by linarith only [z])
    (fun _ hs => small_cutoff_middle_errors (by omega) hk ku hs.1 hs.2)

end LongCycle
