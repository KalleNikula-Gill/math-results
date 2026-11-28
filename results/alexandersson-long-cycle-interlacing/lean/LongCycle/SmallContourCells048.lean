import LongCycle.SmallContourCells042

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk048 : List Cell := [
  ⟨555,565,568005370485,574417234831,383041,842⟩,
  ⟨565,585,556733044218,568714101178,383473,870⟩
]
private theorem checks048 : chunk048.all valid = true := by decide +kernel

private def chunk050 : List Cell := [
  ⟨585,605,545683565878,557477793725,383920,862⟩,
  ⟨605,625,534852546816,546464336364,384381,852⟩
]
private theorem checks050 : chunk050.all valid = true := by decide +kernel

private def chunk052 : List Cell := [
  ⟨625,644,524761506826,535669292447,384832,845⟩,
  ⟨644,664,514344185031,525612344985,385321,848⟩
]
private theorem checks052 : chunk052.all valid = true := by decide +kernel

def prefix048 : List Cell := prefix042 ++ (chunk048 ++ chunk050 ++ chunk052)
theorem verified048 : prefix048.all valid = true := all_join verified042 (all_join (all_join (checks048) checks050) checks052)

end LongCycle.SmallContour
