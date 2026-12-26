module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum10 : case2RowBlockCheck 10 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt10]
  decide +kernel
#print axioms case2Enum10

end Conjectures.Erdos.P931.FourThree
