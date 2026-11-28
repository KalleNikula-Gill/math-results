import LongCycle.SmallContourCells096

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk102 : List Cell := [
  ⟨2500,2578,74939928296,83086598142,487676,740⟩,
  ⟨2578,2656,69260948478,76911039192,493666,722⟩
]
private theorem checks102 : chunk102.all valid = true := by decide +kernel

private def chunk104 : List Cell := [
  ⟨2656,2734,64010770840,71196148058,499760,728⟩,
  ⟨2734,2812,59157135216,65907437437,505954,739⟩
]
private theorem checks104 : chunk104.all valid = true := by decide +kernel

private def chunk106 : List Cell := [
  ⟨2812,2890,54670199639,61013011124,512244,746⟩,
  ⟨2890,2968,50522359743,56483368643,518627,749⟩
]
private theorem checks106 : chunk106.all valid = true := by decide +kernel

def prefix102 : List Cell := prefix096 ++ (chunk102 ++ chunk104 ++ chunk106)
theorem verified102 : prefix102.all valid = true := all_join verified096 (all_join (all_join (checks102) checks104) checks106)

end LongCycle.SmallContour
