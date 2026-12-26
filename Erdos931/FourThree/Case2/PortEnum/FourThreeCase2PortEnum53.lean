module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum53 : case2RowBlockCheck 53 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt53]
  decide +kernel
#print axioms case2Enum53

end Conjectures.Erdos.P931.FourThree
