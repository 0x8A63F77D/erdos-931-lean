module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum92 : case3RowBlockCheck 92 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt92]
  decide +kernel
#print axioms case3Enum92

end Conjectures.Erdos.P931.FourThree
