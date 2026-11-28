import LongCycle.SmallContourCells114

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk120 : List Cell := [
  ⟨4218,4375,12121003638,15243105588,646335,687⟩,
  ⟨4375,4687,8822613043,13062150499,677099,792⟩
]
private theorem checks120 : chunk120.all valid = true := by decide +kernel

private def chunk122 : List Cell := [
  ⟨4687,5000,6412709684,9613274031,708607,725⟩,
  ⟨5000,5312,4663978458,7070680958,740577,692⟩
]
private theorem checks122 : chunk122.all valid = true := by decide +kernel

private def chunk124 : List Cell := [
  ⟨5312,5625,3387312219,5207586831,773143,654⟩,
  ⟨5625,5937,2461641333,3833057512,806037,681⟩
]
private theorem checks124 : chunk124.all valid = true := by decide +kernel

def prefix120 : List Cell := prefix114 ++ (chunk120 ++ chunk122 ++ chunk124)
theorem verified120 : prefix120.all valid = true := all_join verified114 (all_join (all_join (checks120) checks122) checks124)

end LongCycle.SmallContour
