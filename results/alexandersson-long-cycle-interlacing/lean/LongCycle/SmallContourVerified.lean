import LongCycle.SmallContourCells138

namespace LongCycle.SmallContour
set_option maxRecDepth 20000

theorem data_valid : cells.all valid = true :=
  (congrArg (fun (a : List Cell) => a.all valid) (show cells=prefix138 from rfl)).trans verified138

theorem data_covers : covers cells 0 = true := by decide +kernel
end LongCycle.SmallContour

#print axioms LongCycle.SmallContour.data_valid
