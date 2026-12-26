module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum30 : case2RowBlockCheck 30 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt30]
  decide +kernel
#print axioms case2Enum30

end Conjectures.Erdos.P931.FourThree
