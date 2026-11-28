import LongCycle.StripChecker

namespace LongCycle.Finite.ExtendedStrip

/-- Arithmetic and root-box checks for minimum cycle lengths 15 through 26. -/
theorem batch015 : every 12 (fun i => stripValid (i+15)) = true := by native_decide

end LongCycle.Finite.ExtendedStrip
