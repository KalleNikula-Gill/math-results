import LongCycle.StripChecker

namespace LongCycle.Finite.ExtendedStrip

/-- Arithmetic and root-box checks for minimum cycle lengths 63 through 74. -/
theorem batch063 : every 12 (fun i => stripValid (i+63)) = true := by native_decide

end LongCycle.Finite.ExtendedStrip
