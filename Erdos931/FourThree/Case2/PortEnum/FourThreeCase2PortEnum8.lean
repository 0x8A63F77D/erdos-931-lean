module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum8 : case2RowBlockCheck 8 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt8]
  decide +kernel
#print axioms case2Enum8

end Conjectures.Erdos.P931.FourThree
