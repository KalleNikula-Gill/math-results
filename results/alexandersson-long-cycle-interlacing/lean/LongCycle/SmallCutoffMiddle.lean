import LongCycle.LargeContour
import LongCycle.SmallContourGlue

noncomputable section
namespace LongCycle
open Real

/-- Both normalized angular comparisons on the complete moving middle
interval, for every degree at least 256 and every cutoff from 3 through 10. -/
theorem small_cutoff_middle_errors {n k : ℕ} (hn : 256≤n) (hk : 3≤k) (hsmall : k≤10)
    {s : ℝ} (hs : 0≤s) (hsn : s≤3*Real.sqrt n) : HalfAngularErrors n (k-1) s := by
  have e : k-1+1=k := by omega
  rcases le_total s (2*(k:ℝ)) with near|far
  · exact halfAngularErrors_small_coordinate (by omega) (by omega) hn hs (by simpa only [e] using near)
  · exact halfAngularErrors_large_coordinate (by omega) hn (by simpa only [e] using far) hsn

end LongCycle
