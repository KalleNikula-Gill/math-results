import LongCycle.SmallContourCells054

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk060 : List Cell := [
  ⟨781,800,448766482389,458492618169,389024,826⟩,
  ⟨800,820,439852387014,449889807661,389623,824⟩
]
private theorem checks060 : chunk060.all valid = true := by decide +kernel

private def chunk062 : List Cell := [
  ⟨820,839,431547429396,441009211313,390205,815⟩,
  ⟨839,859,422974068393,432735690972,390831,814⟩
]
private theorem checks062 : chunk062.all valid = true := by decide +kernel

private def chunk064 : List Cell := [
  ⟨859,878,414986585127,424194992309,391439,811⟩,
  ⟨878,898,406740983315,416238110727,392091,813⟩
]
private theorem checks064 : chunk064.all valid = true := by decide +kernel

def prefix060 : List Cell := prefix054 ++ (chunk060 ++ chunk062 ++ chunk064)
theorem verified060 : prefix060.all valid = true := all_join verified054 (all_join (all_join (checks060) checks062) checks064)

end LongCycle.SmallContour
