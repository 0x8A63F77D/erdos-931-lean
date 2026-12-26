module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum75 : case2RowBlockCheck 75 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt75]
  decide +kernel
#print axioms case2Enum75

end Conjectures.Erdos.P931.FourThree
