import LongCycle.SmallContourCells108

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk114 : List Cell := [
  ⟨3437,3515,29032061570,32904947726,565720,736⟩,
  ⟨3515,3593,26824152273,30467725365,572733,727⟩
]
private theorem checks114 : chunk114.all valid = true := by decide +kernel

private def chunk116 : List Cell := [
  ⟨3593,3750,22874397130,28211676996,587047,808⟩,
  ⟨3750,3906,19524110795,24166220023,601517,768⟩
]
private theorem checks116 : chunk116.all valid = true := by decide +kernel

private def chunk118 : List Cell := [
  ⟨3906,4062,16662888792,20723205418,616216,731⟩,
  ⟨4062,4218,14219577777,17772363699,631128,712⟩
]
private theorem checks118 : chunk118.all valid = true := by decide +kernel

def prefix114 : List Cell := prefix108 ++ (chunk114 ++ chunk116 ++ chunk118)
theorem verified114 : prefix114.all valid = true := all_join verified108 (all_join (all_join (checks114) checks116) checks118)

end LongCycle.SmallContour
