module
public import Conjectures.Erdos.P931.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum41 : case2RowBlockCheck 41 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt41]
  decide +kernel
#print axioms case2Enum41

end Conjectures.Erdos.P931.FourThree
