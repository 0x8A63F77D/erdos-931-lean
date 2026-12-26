module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum117 : case3RowBlockCheck 117 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt117]
  decide +kernel
#print axioms case3Enum117

end Conjectures.Erdos.P931.FourThree
