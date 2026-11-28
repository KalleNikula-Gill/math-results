import LongCycle.HintData

namespace LongCycle.Finite

/-- The embedded hints must place two strictly opposite signs inside every gap.
The additional 16,129 brackets belong to the common single-cycle seed rows. -/
theorem arithmetic_through_256 :
    checkAll hints.toUTF8 256 = some (16129,1349502) := by native_decide

end LongCycle.Finite

#print axioms LongCycle.Finite.arithmetic_through_256
