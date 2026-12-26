module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum66 : case3RowBlockCheck 66 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt66]
  decide +kernel
#print axioms case3Enum66

end Conjectures.Erdos.P931.FourThree
