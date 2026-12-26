module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum87 : case3RowBlockCheck 87 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt87]
  decide +kernel
#print axioms case3Enum87

end Conjectures.Erdos.P931.FourThree
