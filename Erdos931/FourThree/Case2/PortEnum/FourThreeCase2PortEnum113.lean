module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum113 : case2RowBlockCheck 113 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt113]
  decide +kernel
#print axioms case2Enum113

end Conjectures.Erdos.P931.FourThree
