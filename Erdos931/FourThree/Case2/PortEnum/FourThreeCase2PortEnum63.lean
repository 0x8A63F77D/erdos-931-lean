module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum63 : case2RowBlockCheck 63 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt63]
  decide +kernel
#print axioms case2Enum63

end Conjectures.Erdos.P931.FourThree
