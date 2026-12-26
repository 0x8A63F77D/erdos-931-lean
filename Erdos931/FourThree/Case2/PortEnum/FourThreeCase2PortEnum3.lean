module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum3 : case2RowBlockCheck 3 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt3]
  decide +kernel
#print axioms case2Enum3

end Conjectures.Erdos.P931.FourThree
