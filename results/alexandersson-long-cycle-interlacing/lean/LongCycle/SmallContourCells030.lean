import LongCycle.SmallContourCells024

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk030 : List Cell := [
  ⟨399,404,667431098645,671199154678,380097,854⟩,
  ⟨404,409,664096991180,667856763904,380174,854⟩
]
private theorem checks030 : chunk030.all valid = true := by decide +kernel

private def chunk032 : List Cell := [
  ⟨409,414,660779474289,664531082026,380252,854⟩,
  ⟨414,419,657478465741,661222025191,380331,854⟩
]
private theorem checks032 : chunk032.all valid = true := by decide +kernel

private def chunk034 : List Cell := [
  ⟨419,429,650925646769,657929509969,380491,871⟩,
  ⟨429,438,645083751547,651393772744,380639,867⟩
]
private theorem checks034 : chunk034.all valid = true := by decide +kernel

def prefix030 : List Cell := prefix024 ++ (chunk030 ++ chunk032 ++ chunk034)
theorem verified030 : prefix030.all valid = true := all_join verified024 (all_join (all_join (checks030) checks032) checks034)

end LongCycle.SmallContour
