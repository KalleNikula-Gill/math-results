import LongCycle.SmallContourCells090

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk096 : List Cell := [
  ⟨2031,2109,120303775016,132259973746,454063,822⟩,
  ⟨2109,2187,111203293065,122412333313,459346,803⟩
]
private theorem checks096 : chunk096.all valid = true := by decide +kernel

private def chunk098 : List Cell := [
  ⟨2187,2265,102788739705,113300564438,464757,789⟩,
  ⟨2265,2343,95008602020,104869480805,470292,772⟩
]
private theorem checks098 : chunk098.all valid = true := by decide +kernel

private def chunk100 : List Cell := [
  ⟨2343,2421,87815221602,97068049595,475947,766⟩,
  ⟨2421,2500,81082583783,89849077767,481792,757⟩
]
private theorem checks100 : chunk100.all valid = true := by decide +kernel

def prefix096 : List Cell := prefix090 ++ (chunk096 ++ chunk098 ++ chunk100)
theorem verified096 : prefix096.all valid = true := all_join verified090 (all_join (all_join (checks096) checks098) checks100)

end LongCycle.SmallContour
