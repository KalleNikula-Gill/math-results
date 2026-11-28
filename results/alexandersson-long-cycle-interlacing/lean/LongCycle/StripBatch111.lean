import LongCycle.StripChecker

namespace LongCycle.Finite.ExtendedStrip

/-- Arithmetic and root-box checks for minimum cycle lengths 111 through 122. -/
theorem batch111 : every 12 (fun i => stripValid (i+111)) = true := by native_decide

end LongCycle.Finite.ExtendedStrip
