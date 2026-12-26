module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum120 : case2RowBlockCheck 120 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt120]
  decide +kernel
#print axioms case2Enum120

end Conjectures.Erdos.P931.FourThree
