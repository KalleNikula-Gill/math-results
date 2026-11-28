import LongCycle.SmallContourCells000

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk006 : List Cell := [
  ⟨156,175,839406787710,855599840626,377577,849⟩,
  ⟨175,195,822773519336,839507211065,377718,862⟩
]
private theorem checks006 : chunk006.all valid = true := by decide +kernel

private def chunk008 : List Cell := [
  ⟨195,214,807276134453,822895739250,377866,867⟩,
  ⟨214,224,799236759600,807420561563,377950,839⟩
]
private theorem checks008 : chunk008.all valid = true := by decide +kernel

private def chunk010 : List Cell := [
  ⟨224,234,791277136377,799393425427,378037,843⟩,
  ⟨234,243,784181011616,791446401319,378119,843⟩
]
private theorem checks010 : chunk010.all valid = true := by decide +kernel

def prefix006 : List Cell := prefix000 ++ (chunk006 ++ chunk008 ++ chunk010)
theorem verified006 : prefix006.all valid = true := all_join verified000 (all_join (all_join (checks006) checks008) checks010)

end LongCycle.SmallContour
