module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum31 : case2RowBlockCheck 31 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt31]
  decide +kernel
#print axioms case2Enum31

end Conjectures.Erdos.P931.FourThree
