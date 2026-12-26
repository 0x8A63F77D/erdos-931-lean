module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum121 : case3RowBlockCheck 121 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt121]
  decide +kernel
#print axioms case3Enum121

end Conjectures.Erdos.P931.FourThree
