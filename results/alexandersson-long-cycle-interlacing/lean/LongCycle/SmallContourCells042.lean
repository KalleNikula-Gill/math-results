import LongCycle.SmallContourCells036

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

private def chunk042 : List Cell := [
  ⟨497,507,601997062843,608646168614,381870,859⟩,
  ⟨507,516,596592647424,602601831451,382044,853⟩
]
private theorem checks042 : chunk042.all valid = true := by decide +kernel

private def chunk044 : List Cell := [
  ⟨516,526,590644406224,597213465123,382240,854⟩,
  ⟨526,536,584755241747,591283100830,382440,851⟩
]
private theorem checks044 : chunk044.all valid = true := by decide +kernel

private def chunk046 : List Cell := [
  ⟨536,546,578924569531,585411853137,382644,848⟩,
  ⟨546,555,573726497007,579599130473,382830,841⟩
]
private theorem checks046 : chunk046.all valid = true := by decide +kernel

def prefix042 : List Cell := prefix036 ++ (chunk042 ++ chunk044 ++ chunk046)
theorem verified042 : prefix042.all valid = true := all_join verified036 (all_join (all_join (checks042) checks044) checks046)

end LongCycle.SmallContour
