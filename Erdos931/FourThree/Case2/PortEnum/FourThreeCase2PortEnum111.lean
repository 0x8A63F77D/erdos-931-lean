module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum111 : case2RowBlockCheck 111 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt111]
  decide +kernel
#print axioms case2Enum111

end Conjectures.Erdos.P931.FourThree
