import LongCycle.StripChecker

namespace LongCycle.Finite.ExtendedStrip

/-- Arithmetic and root-box checks for minimum cycle lengths 87 through 98. -/
theorem batch087 : every 12 (fun i => stripValid (i+87)) = true := by native_decide

end LongCycle.Finite.ExtendedStrip
