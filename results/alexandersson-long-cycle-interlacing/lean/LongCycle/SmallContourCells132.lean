import LongCycle.SmallContourCells126

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk132 : List Cell := [
  ⟨7812,8125,259505782,455016609,1045347,616⟩,
  ⟨8125,8750,135975835,335889595,1115628,749⟩
]
private theorem checks132 : chunk132.all valid = true := by decide +kernel

private def chunk134 : List Cell := [
  ⟨8750,9375,71132162,183410047,1186487,658⟩,
  ⟨9375,10000,37149780,100292695,1257826,567⟩
]
private theorem checks134 : chunk134.all valid = true := by decide +kernel

private def chunk136 : List Cell := [
  ⟨10000,11250,10082773,54920209,1401651,730⟩,
  ⟨11250,12500,2718337,16538514,1546650,485⟩
]
private theorem checks136 : chunk136.all valid = true := by decide +kernel

def prefix132 : List Cell := prefix126 ++ (chunk132 ++ chunk134 ++ chunk136)
theorem verified132 : prefix132.all valid = true := all_join verified126 (all_join (all_join (checks132) checks134) checks136)

end LongCycle.SmallContour
