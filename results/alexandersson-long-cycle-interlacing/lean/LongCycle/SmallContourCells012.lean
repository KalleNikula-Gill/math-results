import LongCycle.SmallContourCells006

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk012 : List Cell := [
  ⟨243,253,776370751757,784361911883,378213,849⟩,
  ⟨253,263,768637979420,776564896113,378311,852⟩
]
private theorem checks012 : chunk012.all valid = true := by decide +kernel

private def chunk014 : List Cell := [
  ⟨263,273,760981928817,768845686974,378413,855⟩,
  ⟨273,282,754156453509,761203505041,378508,854⟩
]
private theorem checks014 : chunk014.all valid = true := by decide +kernel

private def chunk016 : List Cell := [
  ⟨282,292,746644091395,754390761683,378618,860⟩,
  ⟨292,302,739206272595,746892812131,378731,862⟩
]
private theorem checks016 : chunk016.all valid = true := by decide +kernel

def prefix012 : List Cell := prefix006 ++ (chunk012 ++ chunk014 ++ chunk016)
theorem verified012 : prefix012.all valid = true := all_join verified006 (all_join (all_join (checks012) checks014) checks016)

end LongCycle.SmallContour
