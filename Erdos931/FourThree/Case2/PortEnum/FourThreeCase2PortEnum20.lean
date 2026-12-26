module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum20 : case2RowBlockCheck 20 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt20]
  decide +kernel
#print axioms case2Enum20

end Conjectures.Erdos.P931.FourThree
