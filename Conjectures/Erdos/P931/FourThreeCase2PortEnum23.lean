module
public import Conjectures.Erdos.P931.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum23 : case2RowBlockCheck 23 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt23]
  decide +kernel
#print axioms case2Enum23

end Conjectures.Erdos.P931.FourThree
