module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum121 : case2RowBlockCheck 121 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt121]
  decide +kernel
#print axioms case2Enum121

end Conjectures.Erdos.P931.FourThree
