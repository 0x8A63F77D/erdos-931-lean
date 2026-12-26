module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum28 : case2RowBlockCheck 28 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt28]
  decide +kernel
#print axioms case2Enum28

end Conjectures.Erdos.P931.FourThree
