module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum44 : case3RowBlockCheck 44 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt44]
  decide +kernel
#print axioms case3Enum44

end Conjectures.Erdos.P931.FourThree
