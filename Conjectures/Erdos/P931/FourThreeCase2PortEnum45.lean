module
public import Conjectures.Erdos.P931.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum45 : case2RowBlockCheck 45 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt45]
  decide +kernel
#print axioms case2Enum45

end Conjectures.Erdos.P931.FourThree
