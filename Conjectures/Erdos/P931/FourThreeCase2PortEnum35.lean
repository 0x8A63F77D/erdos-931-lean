module
public import Conjectures.Erdos.P931.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum35 : case2RowBlockCheck 35 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt35]
  decide +kernel
#print axioms case2Enum35

end Conjectures.Erdos.P931.FourThree
