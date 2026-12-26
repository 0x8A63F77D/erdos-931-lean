module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum87 : case2RowBlockCheck 87 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt87]
  decide +kernel
#print axioms case2Enum87

end Conjectures.Erdos.P931.FourThree
