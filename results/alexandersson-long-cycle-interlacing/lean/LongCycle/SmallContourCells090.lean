import LongCycle.SmallContourCells084

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk090 : List Cell := [
  ⟨1796,1835,158562219827,167005375190,436591,825⟩,
  ⟨1835,1875,152300434223,160661654852,439031,819⟩
]
private theorem checks090 : chunk090.all valid = true := by decide +kernel

private def chunk092 : List Cell := [
  ⟨1875,1914,146432466683,154406446641,441448,807⟩,
  ⟨1914,1953,140789736310,148543060300,443901,795⟩
]
private theorem checks092 : chunk092.all valid = true := by decide +kernel

private def chunk094 : List Cell := [
  ⟨1953,1992,135363630163,142903165008,446390,782⟩,
  ⟨1992,2031,130145863406,137478210219,448913,767⟩
]
private theorem checks094 : chunk094.all valid = true := by decide +kernel

def prefix090 : List Cell := prefix084 ++ (chunk090 ++ chunk092 ++ chunk094)
theorem verified090 : prefix090.all valid = true := all_join verified084 (all_join (all_join (checks090) checks092) checks094)

end LongCycle.SmallContour
