module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum115 : case2RowBlockCheck 115 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt115]
  decide +kernel
#print axioms case2Enum115

end Conjectures.Erdos.P931.FourThree
