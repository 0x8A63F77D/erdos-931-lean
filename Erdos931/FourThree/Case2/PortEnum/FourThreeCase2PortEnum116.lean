module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum116 : case2RowBlockCheck 116 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt116]
  decide +kernel
#print axioms case2Enum116

end Conjectures.Erdos.P931.FourThree
