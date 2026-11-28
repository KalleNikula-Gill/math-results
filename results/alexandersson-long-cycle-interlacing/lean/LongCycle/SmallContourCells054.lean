import LongCycle.SmallContourCells048

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk054 : List Cell := [
  ⟨664,683,504638607234,515230780545,385799,844⟩,
  ⟨683,703,494619240893,505559012759,386316,846⟩
]
private theorem checks054 : chunk054.all valid = true := by decide +kernel

private def chunk056 : List Cell := [
  ⟨703,722,485284456764,495575031164,386820,841⟩,
  ⟨722,742,475647900794,486273635538,387365,842⟩
]
private theorem checks056 : chunk056.all valid = true := by decide +kernel

private def chunk058 : List Cell := [
  ⟨742,761,466669797895,476671953593,387895,835⟩,
  ⟨761,781,457401481410,467726693980,388467,834⟩
]
private theorem checks058 : chunk058.all valid = true := by decide +kernel

def prefix054 : List Cell := prefix048 ++ (chunk054 ++ chunk056 ++ chunk058)
theorem verified054 : prefix054.all valid = true := all_join verified048 (all_join (all_join (checks054) checks056) checks058)

end LongCycle.SmallContour
