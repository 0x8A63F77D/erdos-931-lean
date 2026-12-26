module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum34 : case2RowBlockCheck 34 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt34]
  decide +kernel
#print axioms case2Enum34

end Conjectures.Erdos.P931.FourThree
