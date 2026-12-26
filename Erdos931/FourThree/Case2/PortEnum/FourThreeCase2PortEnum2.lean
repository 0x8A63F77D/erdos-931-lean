module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum2 : case2RowBlockCheck 2 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt2]
  decide +kernel
#print axioms case2Enum2

end Conjectures.Erdos.P931.FourThree
