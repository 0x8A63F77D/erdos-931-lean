module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum67 : case2RowBlockCheck 67 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt67]
  decide +kernel
#print axioms case2Enum67

end Conjectures.Erdos.P931.FourThree
