module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum14 : case2RowBlockCheck 14 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt14]
  decide +kernel
#print axioms case2Enum14

end Conjectures.Erdos.P931.FourThree
