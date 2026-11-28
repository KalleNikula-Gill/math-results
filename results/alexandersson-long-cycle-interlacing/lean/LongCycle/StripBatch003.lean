import LongCycle.StripChecker

namespace LongCycle.Finite.ExtendedStrip

/-- Arithmetic and root-box checks for minimum cycle lengths 3 through 14. -/
theorem batch003 : every 12 (fun i => stripValid (i+3)) = true := by native_decide

end LongCycle.Finite.ExtendedStrip
