module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum95 : case2RowBlockCheck 95 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt95]
  decide +kernel
#print axioms case2Enum95

end Conjectures.Erdos.P931.FourThree
