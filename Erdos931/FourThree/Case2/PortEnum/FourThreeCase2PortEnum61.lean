module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum61 : case2RowBlockCheck 61 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt61]
  decide +kernel
#print axioms case2Enum61

end Conjectures.Erdos.P931.FourThree
