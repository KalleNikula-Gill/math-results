import LongCycle.SmallContourCells018

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk024 : List Cell := [
  ⟨360,370,690549486732,697852782319,379598,871⟩,
  ⟨370,375,687100350572,690918868012,379669,854⟩
]
private theorem checks024 : chunk024.all valid = true := by decide +kernel

private def chunk026 : List Cell := [
  ⟨375,380,683668375095,687477890166,379740,854⟩,
  ⟨380,385,680253475253,684054116002,379813,854⟩
]
private theorem checks026 : chunk026.all valid = true := by decide +kernel

private def chunk028 : List Cell := [
  ⟨385,390,676855566420,680647459175,379886,854⟩,
  ⟨390,399,670781879327,677257833775,380021,869⟩
]
private theorem checks028 : chunk028.all valid = true := by decide +kernel

def prefix024 : List Cell := prefix018 ++ (chunk024 ++ chunk026 ++ chunk028)
theorem verified024 : prefix024.all valid = true := all_join verified018 (all_join (all_join (checks024) checks026) checks028)

end LongCycle.SmallContour
