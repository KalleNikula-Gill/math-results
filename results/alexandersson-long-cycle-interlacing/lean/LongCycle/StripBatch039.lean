import LongCycle.StripChecker

namespace LongCycle.Finite.ExtendedStrip

/-- Arithmetic and root-box checks for minimum cycle lengths 39 through 50. -/
theorem batch039 : every 12 (fun i => stripValid (i+39)) = true := by native_decide

end LongCycle.Finite.ExtendedStrip
