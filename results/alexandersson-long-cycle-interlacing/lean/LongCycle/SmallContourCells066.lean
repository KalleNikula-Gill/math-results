import LongCycle.SmallContourCells060

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk066 : List Cell := [
  ⟨898,917,399058884054,408024251769,392724,808⟩,
  ⟨917,937,391128558475,400371845420,393403,809⟩
]
private theorem checks066 : chunk066.all valid = true := by decide +kernel

private def chunk068 : List Cell := [
  ⟨937,976,376113152883,392472271709,394767,864⟩,
  ⟨976,1015,361672022628,377515287177,396180,855⟩
]
private theorem checks068 : chunk068.all valid = true := by decide +kernel

private def chunk070 : List Cell := [
  ⟨1015,1054,347783286960,363130449371,397644,844⟩,
  ⟨1054,1093,334425895666,349295790189,399157,830⟩
]
private theorem checks070 : chunk070.all valid = true := by decide +kernel

def prefix066 : List Cell := prefix060 ++ (chunk066 ++ chunk068 ++ chunk070)
theorem verified066 : prefix066.all valid = true := all_join verified060 (all_join (all_join (checks066) checks068) checks070)

end LongCycle.SmallContour
