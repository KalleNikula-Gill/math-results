import LongCycle.SmallContourCells012

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk018 : List Cell := [
  ⟨302,312,731842260309,739469673490,378847,864⟩,
  ⟨312,321,725277150698,732120596459,378955,862⟩
]
private theorem checks018 : chunk018.all valid = true := by decide +kernel

private def chunk020 : List Cell := [
  ⟨321,331,718051366817,725569136582,379079,867⟩,
  ⟨331,341,710897293489,718358739202,379207,869⟩
]
private theorem checks020 : chunk020.all valid = true := by decide +kernel

private def chunk022 : List Cell := [
  ⟨341,351,703814221803,711220272788,379338,870⟩,
  ⟨351,360,697499583401,704153016990,379460,867⟩
]
private theorem checks022 : chunk022.all valid = true := by decide +kernel

def prefix018 : List Cell := prefix012 ++ (chunk018 ++ chunk020 ++ chunk022)
theorem verified018 : prefix018.all valid = true := all_join verified012 (all_join (all_join (checks018) checks020) checks022)

end LongCycle.SmallContour
