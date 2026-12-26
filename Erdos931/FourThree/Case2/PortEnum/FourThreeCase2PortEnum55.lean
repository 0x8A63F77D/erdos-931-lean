module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum55 : case2RowBlockCheck 55 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt55]
  decide +kernel
#print axioms case2Enum55

end Conjectures.Erdos.P931.FourThree
