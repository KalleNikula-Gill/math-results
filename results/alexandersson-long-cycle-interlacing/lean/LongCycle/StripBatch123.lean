import LongCycle.StripChecker

namespace LongCycle.Finite.ExtendedStrip

/-- Arithmetic and root-box checks for minimum cycle lengths 123 through 134. -/
theorem batch123 : every 12 (fun i => stripValid (i+123)) = true := by native_decide

end LongCycle.Finite.ExtendedStrip
