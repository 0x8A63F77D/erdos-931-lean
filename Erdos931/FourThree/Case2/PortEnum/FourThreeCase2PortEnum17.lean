module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum17 : case2RowBlockCheck 17 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt17]
  decide +kernel
#print axioms case2Enum17

end Conjectures.Erdos.P931.FourThree
