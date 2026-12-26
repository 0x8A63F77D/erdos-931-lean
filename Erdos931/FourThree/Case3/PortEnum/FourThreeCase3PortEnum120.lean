module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum120 : case3RowBlockCheck 120 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt120]
  decide +kernel
#print axioms case3Enum120

end Conjectures.Erdos.P931.FourThree
