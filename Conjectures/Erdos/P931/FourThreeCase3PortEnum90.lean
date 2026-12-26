module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum90 : case3RowBlockCheck 90 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt90]
  decide +kernel
#print axioms case3Enum90

end Conjectures.Erdos.P931.FourThree
