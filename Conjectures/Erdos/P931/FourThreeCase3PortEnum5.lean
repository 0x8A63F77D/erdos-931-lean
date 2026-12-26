module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum5 : case3RowBlockCheck 5 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt5]
  decide +kernel
#print axioms case3Enum5

end Conjectures.Erdos.P931.FourThree
