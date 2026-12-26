module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum129 : case3RowBlockCheck 129 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt129]
  decide +kernel
#print axioms case3Enum129

end Conjectures.Erdos.P931.FourThree
