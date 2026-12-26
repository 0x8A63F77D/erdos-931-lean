module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum29 : case2RowBlockCheck 29 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt29]
  decide +kernel
#print axioms case2Enum29

end Conjectures.Erdos.P931.FourThree
