module
public import Conjectures.Erdos.P931.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum90 : case2RowBlockCheck 90 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt90]
  decide +kernel
#print axioms case2Enum90

end Conjectures.Erdos.P931.FourThree
