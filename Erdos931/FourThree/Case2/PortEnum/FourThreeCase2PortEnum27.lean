module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum27 : case2RowBlockCheck 27 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt27]
  decide +kernel
#print axioms case2Enum27

end Conjectures.Erdos.P931.FourThree
