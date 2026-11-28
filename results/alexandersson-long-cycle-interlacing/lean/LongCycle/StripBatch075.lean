import LongCycle.StripChecker

namespace LongCycle.Finite.ExtendedStrip

/-- Arithmetic and root-box checks for minimum cycle lengths 75 through 86. -/
theorem batch075 : every 12 (fun i => stripValid (i+75)) = true := by native_decide

end LongCycle.Finite.ExtendedStrip
