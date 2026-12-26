module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum108 : case2RowBlockCheck 108 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt108]
  decide +kernel
#print axioms case2Enum108

end Conjectures.Erdos.P931.FourThree
