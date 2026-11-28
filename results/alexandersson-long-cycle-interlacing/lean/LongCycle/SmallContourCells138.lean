import LongCycle.SmallContourCells132

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk138 : List Cell := [
  ⟨12500,15000,193607,5008334,1839056,606⟩,
  ⟨15000,17500,13411,466978,2133572,196⟩
]
private theorem checks138 : chunk138.all valid = true := by decide +kernel

private def chunk140 : List Cell := [
  ⟨17500,20000,899,44504,2429430,57⟩
]
private theorem checks140 : chunk140.all valid = true := by decide +kernel

def prefix138 : List Cell := prefix132 ++ (chunk138 ++ chunk140)
theorem verified138 : prefix138.all valid = true := all_join verified132 (all_join (checks138) checks140)

end LongCycle.SmallContour
