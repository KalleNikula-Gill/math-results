import LongCycle.StripChecker

namespace LongCycle.Finite.ExtendedStrip

/-- Arithmetic and root-box checks for minimum cycle lengths 135 through 144. -/
theorem batch135 : every 10 (fun i => stripValid (i+135)) = true := by native_decide

end LongCycle.Finite.ExtendedStrip
