import LongCycle.SmallContourData

namespace LongCycle.SmallContour

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem all_join {a b : List Cell} (ha : a.all valid=true) (hb : b.all valid=true) :
  (a++b).all valid=true := by simp only [List.all_append,ha,hb,Bool.true_and]

private def chunk000 : List Cell := [
  ⟨0,39,961747851780,1000000000000,377022,833⟩,
  ⟨39,78,924953433192,961753565941,377109,862⟩
]
private theorem checks000 : chunk000.all valid = true := by decide +kernel

private def chunk002 : List Cell := [
  ⟨78,97,907539323954,924975415560,377172,805⟩,
  ⟨97,117,889561401986,907572680193,377254,821⟩
]
private theorem checks002 : chunk002.all valid = true := by decide +kernel

private def chunk004 : List Cell := [
  ⟨117,136,872811090442,889608970483,377346,829⟩,
  ⟨136,156,855518509008,872874153339,377457,843⟩
]
private theorem checks004 : chunk004.all valid = true := by decide +kernel

def prefix000 : List Cell := chunk000 ++ chunk002 ++ chunk004
theorem verified000 : prefix000.all valid = true := all_join (all_join (checks000) checks002) checks004

end LongCycle.SmallContour
