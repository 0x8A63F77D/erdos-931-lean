module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum22 : case2RowBlockCheck 22 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt22]
  decide +kernel
#print axioms case2Enum22

end Conjectures.Erdos.P931.FourThree
