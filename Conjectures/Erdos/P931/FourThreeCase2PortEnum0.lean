module
public import Conjectures.Erdos.P931.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum0 : case2RowBlockCheck 0 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt0]
  decide +kernel
#print axioms case2Enum0

end Conjectures.Erdos.P931.FourThree
