import LongCycle.SmallContourCells030

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk036 : List Cell := [
  ⟨438,448,638653990011,645567353161,380807,869⟩,
  ⟨448,458,632288068165,639154891844,380978,868⟩
]
private theorem checks036 : chunk036.all valid = true := by decide +kernel

private def chunk038 : List Cell := [
  ⟨458,468,625985354620,632806372237,381153,867⟩,
  ⟨468,477,620366438697,626521154292,381313,862⟩
]
private theorem checks038 : chunk038.all valid = true := by decide +kernel

private def chunk040 : List Cell := [
  ⟨477,487,614182103674,620918057244,381495,863⟩,
  ⟨487,497,608059180880,614751372101,381681,861⟩
]
private theorem checks040 : chunk040.all valid = true := by decide +kernel

def prefix036 : List Cell := prefix030 ++ (chunk036 ++ chunk038 ++ chunk040)
theorem verified036 : prefix036.all valid = true := all_join verified030 (all_join (all_join (checks036) checks038) checks040)

end LongCycle.SmallContour
