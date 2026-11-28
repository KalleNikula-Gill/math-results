import LongCycle.StripChecker

namespace LongCycle.Finite.ExtendedStrip

/-- Arithmetic and root-box checks for minimum cycle lengths 27 through 38. -/
theorem batch027 : every 12 (fun i => stripValid (i+27)) = true := by native_decide

end LongCycle.Finite.ExtendedStrip
