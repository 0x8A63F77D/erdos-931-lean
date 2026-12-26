module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum78 : case2RowBlockCheck 78 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt78]
  decide +kernel
#print axioms case2Enum78

end Conjectures.Erdos.P931.FourThree
