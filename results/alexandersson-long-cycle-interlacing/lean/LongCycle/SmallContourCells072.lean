import LongCycle.SmallContourCells066

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk072 : List Cell := [
  ⟨1093,1132,321579597657,335990188157,400719,814⟩,
  ⟨1132,1171,309224910750,323193335682,402330,802⟩
]
private theorem checks072 : chunk072.all valid = true := by decide +kernel

private def chunk074 : List Cell := [
  ⟨1171,1210,297343092584,310885707570,403988,807⟩,
  ⟨1210,1250,285628938475,299048530776,405738,813⟩
]
private theorem checks074 : chunk074.all valid = true := by decide +kernel

private def chunk076 : List Cell := [
  ⟨1250,1289,274650446696,287377631177,407492,811⟩,
  ⟨1289,1328,264092341447,276438835001,409291,810⟩
]
private theorem checks076 : chunk076.all valid = true := by decide +kernel

def prefix072 : List Cell := prefix066 ++ (chunk072 ++ chunk074 ++ chunk076)
theorem verified072 : prefix072.all valid = true := all_join verified066 (all_join (all_join (checks072) checks074) checks076)

end LongCycle.SmallContour
