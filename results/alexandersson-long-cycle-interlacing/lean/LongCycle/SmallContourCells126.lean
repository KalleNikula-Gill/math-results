import LongCycle.SmallContourCells120

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk126 : List Cell := [
  ⟨5937,6250,1786389202,2825125416,839419,697⟩,
  ⟨6250,6562,1297174765,2080960914,873033,701⟩
]
private theorem checks126 : chunk126.all valid = true := by decide +kernel

private def chunk128 : List Cell := [
  ⟨6562,6875,940590689,1534871165,907056,697⟩,
  ⟨6875,7187,682455281,1131394293,941237,684⟩
]
private theorem checks128 : chunk128.all valid = true := by decide +kernel

private def chunk130 : List Cell := [
  ⟨7187,7500,494453553,835095408,975769,667⟩,
  ⟨7500,7812,358466343,616016746,1010405,643⟩
]
private theorem checks130 : chunk130.all valid = true := by decide +kernel

def prefix126 : List Cell := prefix120 ++ (chunk126 ++ chunk128 ++ chunk130)
theorem verified126 : prefix126.all valid = true := all_join verified120 (all_join (all_join (checks126) checks128) checks130)

end LongCycle.SmallContour
