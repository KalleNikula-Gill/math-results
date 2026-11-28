import LongCycle.SmallContourCells072

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk078 : List Cell := [
  ⟨1328,1367,253938586069,265917979350,411136,813⟩,
  ⟨1367,1406,244173753346,255799036153,413025,817⟩
]
private theorem checks078 : chunk078.all valid = true := by decide +kernel

private def chunk080 : List Cell := [
  ⟨1406,1445,234783002426,246066594309,414959,817⟩,
  ⟨1445,1484,225752056625,236705835847,416937,816⟩
]
private theorem checks080 : chunk080.all valid = true := by decide +kernel

private def chunk082 : List Cell := [
  ⟨1484,1523,217067182061,227702513015,418957,813⟩,
  ⟨1523,1562,208715167092,219042926259,421019,819⟩
]
private theorem checks082 : chunk082.all valid = true := by decide +kernel

def prefix078 : List Cell := prefix072 ++ (chunk078 ++ chunk080 ++ chunk082)
theorem verified078 : prefix078.all valid = true := all_join verified072 (all_join (all_join (checks078) checks080) checks082)

end LongCycle.SmallContour
