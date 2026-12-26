module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum76 : case2RowBlockCheck 76 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt76]
  decide +kernel
#print axioms case2Enum76

end Conjectures.Erdos.P931.FourThree
