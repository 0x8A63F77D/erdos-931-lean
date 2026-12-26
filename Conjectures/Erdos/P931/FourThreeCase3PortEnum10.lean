module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum10 : case3RowBlockCheck 10 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt10]
  decide +kernel
#print axioms case3Enum10

end Conjectures.Erdos.P931.FourThree
