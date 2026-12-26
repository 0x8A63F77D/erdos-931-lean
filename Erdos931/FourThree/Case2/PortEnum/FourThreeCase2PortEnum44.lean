module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum44 : case2RowBlockCheck 44 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt44]
  decide +kernel
#print axioms case2Enum44

end Conjectures.Erdos.P931.FourThree
