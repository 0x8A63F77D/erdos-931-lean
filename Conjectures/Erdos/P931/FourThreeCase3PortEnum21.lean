module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum21 : case3RowBlockCheck 21 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt21]
  decide +kernel
#print axioms case3Enum21

end Conjectures.Erdos.P931.FourThree
