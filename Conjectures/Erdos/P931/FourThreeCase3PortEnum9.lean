module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum9 : case3RowBlockCheck 9 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt9]
  decide +kernel
#print axioms case3Enum9

end Conjectures.Erdos.P931.FourThree
