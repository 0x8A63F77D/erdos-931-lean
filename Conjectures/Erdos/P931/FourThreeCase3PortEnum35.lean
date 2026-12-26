module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum35 : case3RowBlockCheck 35 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt35]
  decide +kernel
#print axioms case3Enum35

end Conjectures.Erdos.P931.FourThree
