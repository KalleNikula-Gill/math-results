import LongCycle.SmallContourCells078

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk084 : List Cell := [
  ⟨1562,1601,200683302533,210713903044,423124,827⟩,
  ⟨1601,1640,192959362625,202702777514,425269,832⟩
]
private theorem checks084 : chunk084.all valid = true := by decide +kernel

private def chunk086 : List Cell := [
  ⟨1640,1679,185531586710,194997370923,427455,835⟩,
  ⟨1679,1718,178388661609,187585972836,429681,836⟩
]
private theorem checks086 : chunk086.all valid = true := by decide +kernel

private def chunk088 : List Cell := [
  ⟨1718,1757,171519704659,180457323052,431946,834⟩,
  ⟨1757,1796,164914247390,173600594230,434249,831⟩
]
private theorem checks088 : chunk088.all valid = true := by decide +kernel

def prefix084 : List Cell := prefix078 ++ (chunk084 ++ chunk086 ++ chunk088)
theorem verified084 : prefix084.all valid = true := all_join verified078 (all_join (all_join (checks084) checks086) checks088)

end LongCycle.SmallContour
