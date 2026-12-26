module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum1 : case2RowBlockCheck 1 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt1]
  decide +kernel
#print axioms case2Enum1

end Conjectures.Erdos.P931.FourThree
