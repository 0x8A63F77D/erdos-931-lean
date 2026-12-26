module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum9 : case2RowBlockCheck 9 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt9]
  decide +kernel
#print axioms case2Enum9

end Conjectures.Erdos.P931.FourThree
