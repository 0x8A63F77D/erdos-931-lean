module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum27 : case3RowBlockCheck 27 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt27]
  decide +kernel
#print axioms case3Enum27

end Conjectures.Erdos.P931.FourThree
