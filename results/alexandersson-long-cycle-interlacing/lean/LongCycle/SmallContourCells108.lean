import LongCycle.SmallContourCells102

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk108 : List Cell := [
  ⟨2968,3046,46688081590,52291224661,525099,747⟩,
  ⟨3046,3125,43100092230,48411342064,531741,744⟩
]
private theorem checks108 : chunk108.all valid = true := by decide +kernel

private def chunk110 : List Cell := [
  ⟨3125,3203,39827157992,44776119585,538383,738⟩,
  ⟨3203,3281,36801866858,41455775716,545105,743⟩
]
private theorem checks110 : chunk110.all valid = true := by decide +kernel

private def chunk112 : List Cell := [
  ⟨3281,3359,34005549079,38382539546,551903,744⟩,
  ⟨3359,3437,31420937294,35537954566,558776,741⟩
]
private theorem checks112 : chunk112.all valid = true := by decide +kernel

def prefix108 : List Cell := prefix102 ++ (chunk108 ++ chunk110 ++ chunk112)
theorem verified108 : prefix108.all valid = true := all_join verified102 (all_join (all_join (checks108) checks110) checks112)

end LongCycle.SmallContour
