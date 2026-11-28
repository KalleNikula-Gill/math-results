import LongCycle.Certificate

namespace LongCycle.Finite

/-- The executable checker independently rechecks every coefficient of each
recurrence and all left/right endpoint inequalities in the full root chain. -/
theorem validated_geometry_through_256 : certificate hints.toUTF8 256 = true := by native_decide

end LongCycle.Finite
