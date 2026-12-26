module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum55 : case3RowBlockCheck 55 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt55]
  decide +kernel
#print axioms case3Enum55

end Conjectures.Erdos.P931.FourThree
